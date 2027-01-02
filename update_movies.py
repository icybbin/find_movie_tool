#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""找片推薦工具每月自動更新。

- 發現新片：TMDB discover 多路（香港上映、港/台/中/日/韓 origin、
  全球熱門、全球高分），近 13 個月；唔再只靠 Wikidata/IMDb。
- 質量閘：片長 >=60 分鐘、有官方海報 poster_path、有中文簡介先自動入庫；
  排除演唱會/直播/總集編；adult=false。冇海報或冇簡介唔自動入庫。
- 新片一律入 extra_movies.json（movies.json 近大小上限）；
  新 id 由 max(movies, extra)+1 派，唔會同補充片庫撞號。
- 譯名嚴格分 t_hk/t_tw/t_cn（TMDB translations 對應地區），唔跨填；
  日韓原名存 t_jp/t_kr。全繁體、香港地區/語言用字。
- 海報只用 TMDB poster_path，禁用 Wikidata P18/Commons；唔爬 HKMDB。
- IMDb title.ratings 更新現有 IMDb 評分；總數計埋 extra，
  同步 index.html/README.md/manifest.json。
- 需要環境變數 TMDB_API_KEY 先做 TMDB 發現；冇 key 只更新評分並出聲。
"""
import csv, gzip, hashlib, io, json, os, re, sys, time
import urllib.error, urllib.parse, urllib.request
from datetime import date, timedelta
from pathlib import Path
from opencc import OpenCC

BASE = Path(__file__).resolve().parent
MOVIES_PATH = BASE / "movies.json"
EXTRA_PATH = BASE / "extra_movies.json"
INDEX_PATH = BASE / "index.html"
README_PATH = BASE / "README.md"
MANIFEST_PATH = BASE / "manifest.json"
MAX_SIZE = 26_000_000
USER_AGENT = "MovieToolUpdater/2.0 (github.com/icybbin/find_movie_tool)"
cc = OpenCC("s2hk")

def T(v):
    if not isinstance(v, str): return v
    s = cc.convert(v.strip())
    for a, b in [("新加坡","星加坡"),("澳大利亞","澳洲"),("新西蘭","紐西蘭"),("小説","小說")]:
        s = s.replace(a, b)
    return s

GENRE_ZH = {"Action":"動作","Adventure":"冒險","Animation":"動畫","Biography":"傳記",
 "Comedy":"喜劇","Crime":"犯罪","Documentary":"紀錄","Drama":"劇情","Family":"家庭",
 "Fantasy":"奇幻","History":"歷史","Horror":"恐怖","Music":"音樂","Musical":"音樂",
 "Mystery":"懸疑","Romance":"愛情","Sci-Fi":"科幻","Sport":"體育","Thriller":"懸疑",
 "War":"戰爭","Western":"西部","News":"新聞"}
# TMDB genre id -> English genre
TMDB_GENRE = {28:"Action",12:"Adventure",16:"Animation",35:"Comedy",80:"Crime",
 99:"Documentary",18:"Drama",10751:"Family",14:"Fantasy",36:"History",27:"Horror",
 10402:"Music",9648:"Mystery",10749:"Romance",878:"Sci-Fi",10770:"Drama",
 53:"Thriller",10752:"War",37:"Western"}
BRAIN = {"Action":25,"Adventure":30,"Animation":20,"Biography":45,"Comedy":15,
 "Crime":75,"Documentary":50,"Drama":40,"Family":15,"Fantasy":30,"History":50,
 "Horror":65,"Music":20,"Musical":20,"Mystery":90,"Romance":20,"Sci-Fi":80,
 "Sport":25,"Thriller":85,"War":55,"Western":35,"News":50}
WITH = {"Family":["family","solo","partner"],"Animation":["family","solo","partner"],
 "Romance":["partner","solo"],"Comedy":["friends","solo","family"],
 "Action":["friends","solo"],"Horror":["friends","solo"],"Thriller":["friends","solo"],
 "Mystery":["friends","solo"],"Crime":["friends","solo"],"Sci-Fi":["solo","friends","partner"],
 "Drama":["solo","partner","family"],"Fantasy":["solo","friends","family"],
 "Adventure":["solo","friends","family"],"Music":["solo","partner","friends"],
 "Musical":["solo","partner","friends"],"Biography":["solo","friends","partner"],
 "Documentary":["solo","friends"],"History":["solo","friends"],"War":["solo","friends"],
 "Western":["solo","friends"],"Sport":["friends","solo","family"],"News":["solo","friends"]}
PALETTE = ["#0284c7","#0369a1","#065f46","#075985","#0e7490","#0ea5e9","#0f766e",
 "#111111","#111827","#14532d","#15803d","#166534","#1c1917","#1e3a5f","#1e40af",
 "#2563eb","#27272a","#312e81","#334155","#365314","#44403c","#475569","#4d7c0f",
 "#57534e","#6d28d9","#713f12","#7c2d12","#7c3aed","#881337","#b45309","#b91c1c",
 "#be185d","#ca8a04","#db2777","#dc2626","#ea580c","#f59e0b"]
COUNTRY = {"HK":"香港","TW":"台灣","CN":"中國","JP":"日本","KR":"韓國","US":"美國",
 "GB":"英國","FR":"法國","DE":"德國","IT":"意大利","ES":"西班牙","SG":"星加坡",
 "AU":"澳洲","NZ":"紐西蘭","CA":"加拿大","MY":"馬來西亞","TH":"泰國","ID":"印尼",
 "PH":"菲律賓","IN":"印度","SA":"沙特阿拉伯"}
LANG = {"cn":"廣東話","zh":"國語","ja":"日文","ko":"韓文","en":"英文","fr":"法文",
 "de":"德文","es":"西班牙文","it":"意大利文","ms":"馬來文","id":"印尼文","th":"泰文"}
EXCLUDE_RE = re.compile(r"演唱會|音樂會|直播|總集編|棟篤笑|concert|live in|stand-up", re.I)

def derive_moods(genres_zh, brain, rating):
    g, r, out = set(genres_zh), rating or 0, []
    if g & {"喜劇","家庭","音樂","冒險","奇幻"} and brain <= 40 and not g & {"恐怖","犯罪","戰爭","懸疑"}: out.append("relax")
    if "喜劇" in g and not g & {"恐怖","戰爭"} and not {"犯罪","劇情"} <= g: out.append("laugh")
    if g & {"家庭","音樂"} and not g & {"恐怖","戰爭","犯罪","懸疑","動作","科幻"}: out.append("heal")
    if (g & {"劇情","愛情","家庭"} and not g & {"犯罪","恐怖","懸疑","動作","科幻","戰爭","西部"} and r >= 7.0): out.append("cry")
    if (brain >= 55 and g & {"懸疑","科幻","犯罪"}) or (brain >= 45 and g & {"紀錄","歷史","傳記"}): out.append("brain")
    if g & {"恐怖","動作","戰爭","西部","體育"} or ("懸疑" in g and "喜劇" not in g): out.append("thrill")
    if "愛情" in g: out.append("romance")
    return out or ["any"]

def fail(msg):
    print(f"錯誤：{msg}，冇寫入任何檔案。", file=sys.stderr); sys.exit(1)

def http_get(url, timeout=120):
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=timeout) as resp: return resp.read()

def tmdb(path, api_key, params=None):
    q = dict(params or {}); q["api_key"] = api_key
    url = "https://api.themoviedb.org/3" + path + "?" + urllib.parse.urlencode(q)
    for attempt in range(4):
        try:
            req = urllib.request.Request(url, headers={"Accept":"application/json","User-Agent":USER_AGENT})
            with urllib.request.urlopen(req, timeout=30) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as exc:
            if exc.code == 429 and attempt < 3:
                time.sleep(min(float(exc.headers.get("Retry-After", 5) or 5), 60)); continue
            if exc.code in (500,502,503,504) and attempt < 3:
                time.sleep(2*(attempt+1)); continue
            raise
        except (urllib.error.URLError, TimeoutError, ConnectionError):
            if attempt < 3: time.sleep(2*(attempt+1)); continue
            raise

def discover_candidates(api_key):
    since = (date.today() - timedelta(days=400)).isoformat()
    routes = [
        {"region":"HK","with_release_type":"2|3","primary_release_date.gte":since,"sort_by":"popularity.desc"},
        {"with_origin_country":"HK","primary_release_date.gte":since,"sort_by":"primary_release_date.desc"},
        {"with_origin_country":"TW","vote_count.gte":5,"primary_release_date.gte":since,"sort_by":"popularity.desc"},
        {"with_origin_country":"CN","vote_count.gte":5,"primary_release_date.gte":since,"sort_by":"popularity.desc"},
        {"with_origin_country":"JP","vote_count.gte":10,"primary_release_date.gte":since,"sort_by":"popularity.desc"},
        {"with_origin_country":"KR","vote_count.gte":10,"primary_release_date.gte":since,"sort_by":"popularity.desc"},
        {"vote_count.gte":100,"primary_release_date.gte":since,"sort_by":"popularity.desc"},
        {"vote_count.gte":200,"primary_release_date.gte":since,"sort_by":"vote_average.desc"},
    ]
    found = {}
    for params in routes:
        for page in range(1, 6):
            data = tmdb("/discover/movie", api_key,
                        {**params, "include_adult":"false", "language":"zh-HK", "page":page})
            for m in data.get("results") or []:
                if m.get("id") and not m.get("adult"): found[m["id"]] = m
            if page >= (data.get("total_pages") or 1): break
            time.sleep(0.1)
    return list(found.values())

def norm_title(s):
    return re.sub(r"[\s\W_]+", "", (s or "").lower())

def build_record(detail, translations, next_id):
    hk, tw, cn, en = (detail[l] for l in ("zh-HK","zh-TW","zh-CN","en-US"))
    runtime = hk.get("runtime") or 0
    poster = hk.get("poster_path")
    overviews = [d.get("overview") for d in (hk, tw, cn) if d.get("overview")]
    if runtime < 60 or not poster or not overviews: return None
    title_probe = hk.get("title") or en.get("title") or ""
    if EXCLUDE_RE.search(title_probe): return None
    tr = {}
    for t in translations:
        if t.get("iso_639_1") == "zh" and (t.get("data") or {}).get("title"):
            tr[t.get("iso_3166_1")] = T(t["data"]["title"])
    t_hk, t_tw, t_cn = tr.get("HK"), tr.get("TW"), tr.get("CN")
    origins = hk.get("origin_country") or []
    orig_title = hk.get("original_title")
    if "HK" in origins and not t_hk: t_hk = T(hk.get("title"))
    if "TW" in origins and not t_tw: t_tw = T(orig_title)
    if "CN" in origins and not t_cn: t_cn = T(orig_title)
    if "HK" in origins: title = t_hk
    elif "TW" in origins: title = t_tw
    elif "CN" in origins: title = t_cn
    else: title = t_hk or t_tw or t_cn or en.get("title")
    if not title: return None
    genres_en = [TMDB_GENRE[g["id"]] for g in hk.get("genres", []) if g.get("id") in TMDB_GENRE] or ["Drama"]
    genres = []
    for g in genres_en:
        if GENRE_ZH[g] not in genres: genres.append(GENRE_ZH[g])
    brain = round(sum(BRAIN[g] for g in genres_en) / len(genres_en))
    with_ = []
    for g in genres_en:
        for w in WITH[g]:
            if w not in with_: with_.append(w)
    with_.sort(key=lambda x: ["solo","partner","friends","family"].index(x))
    region = " / ".join(COUNTRY.get(c, c) for c in origins) or "其他"
    lang = LANG.get(hk.get("original_language"), "其他")
    rating = round(hk["vote_average"], 1) if hk.get("vote_count") else None
    rec = {"id": next_id, "title": title,
           "year": int((hk.get("release_date") or "0")[:4] or 0),
           "dur": runtime, "genres": genres, "lang": lang, "region": region,
           "brain": brain, "moods": derive_moods(genres, brain, rating),
           "with": with_,
           "color": PALETTE[int(hashlib.md5(title.encode()).hexdigest(),16) % len(PALETTE)],
           "desc": T(max(overviews, key=len)), "src": "tmdb",
           "tmdb_id": hk["id"], "poster": poster}
    if en.get("title") and en["title"] != title: rec["en"] = en["title"]
    if t_hk: rec["t_hk"] = t_hk
    if t_tw: rec["t_tw"] = t_tw
    if t_cn: rec["t_cn"] = t_cn
    if "JP" in origins and orig_title: rec["t_jp"] = orig_title
    if "KR" in origins and orig_title: rec["t_kr"] = orig_title
    imdb = (hk.get("external_ids") or {}).get("imdb_id") or hk.get("imdb_id")
    if imdb: rec["tconst"] = imdb
    if rating is not None:
        rec["rating"] = rating; rec["votes"] = hk["vote_count"]; rec["rating_src"] = "TMDB"
    return rec

def main():
    dry = os.environ.get("DRY_RUN") == "1"
    try:
        movies = json.loads(MOVIES_PATH.read_text(encoding="utf-8"))
        extra = json.loads(EXTRA_PATH.read_text(encoding="utf-8")) if EXTRA_PATH.exists() else []
    except Exception as exc: fail(f"讀唔到片庫：{exc}")
    old_total = len(movies) + len(extra)
    allrec = movies + extra
    # IMDb 評分更新（只更新 IMDb 來源評分）
    wanted = {m["tconst"] for m in allrec if m.get("tconst")}
    ratings = {}
    try:
        raw = http_get("https://datasets.imdbws.com/title.ratings.tsv.gz", timeout=300)
        with gzip.GzipFile(fileobj=io.BytesIO(raw)) as gz:
            for row in csv.DictReader(io.TextIOWrapper(gz, encoding="utf-8"), delimiter="\t"):
                if row["tconst"] in wanted: ratings[row["tconst"]] = row
    except Exception as exc: fail(f"下載 IMDb 數據失敗：{exc}")
    rating_changed = 0
    for m in movies:
        if m.get("rating_src") not in (None, "IMDb"): continue
        r = ratings.get(m.get("tconst"))
        if not r: continue
        nr, nv = float(r["averageRating"]), int(r["numVotes"])
        if m.get("rating") != nr or m.get("votes") != nv:
            m["rating"], m["votes"], m["rating_src"] = nr, nv, "IMDb"
            rating_changed += 1
    # TMDB 發現新片
    added = []
    api_key = os.environ.get("TMDB_API_KEY", "").strip()
    if not api_key:
        print("冇 TMDB_API_KEY，跳過 TMDB 發現新片（只更新評分）。")
    else:
        existing_tmdb = {m["tmdb_id"] for m in allrec if m.get("tmdb_id")}
        existing_tconst = {m["tconst"] for m in allrec if m.get("tconst")}
        existing_ty = {(norm_title(m["title"]), m["year"]) for m in allrec}
        next_id = max(m["id"] for m in allrec) + 1
        for cand in discover_candidates(api_key):
            if cand["id"] in existing_tmdb: continue
            year = int((cand.get("release_date") or "0")[:4] or 0)
            if (norm_title(cand.get("title")), year) in existing_ty: continue
            detail, translations = {}, []
            for lang in ("zh-HK","zh-TW","zh-CN","en-US"):
                d = tmdb(f"/movie/{cand['id']}", api_key,
                         {"language": lang, "append_to_response": "translations,external_ids"})
                detail[lang] = d
                if lang == "zh-HK":
                    translations = (d.get("translations") or {}).get("translations", [])
                time.sleep(0.05)
            rec = build_record(detail, translations, next_id)
            if not rec: continue
            if rec.get("tconst") in existing_tconst: continue
            if (norm_title(rec["title"]), rec["year"]) in existing_ty: continue
            added.append(rec); next_id += 1
            existing_tmdb.add(rec["tmdb_id"])
            if rec.get("tconst"): existing_tconst.add(rec["tconst"])
            existing_ty.add((norm_title(rec["title"]), rec["year"]))
    extra_new = extra + added
    new_total = len(movies) + len(extra_new)
    ids = [m["id"] for m in movies + extra_new]
    if len(set(ids)) != len(ids) or any(not isinstance(i,int) or i<=0 for i in ids):
        fail("id 重複或唔係正整數")
    payload_m = json.dumps(movies, ensure_ascii=False, separators=(",",":"))
    if len(payload_m.encode()) > MAX_SIZE: fail("movies.json 超過 26 MB")
    print(f"新增 {len(added)} 部" + (f"：{'、'.join(m['title'] for m in added)}" if added else ""))
    print(f"評分更新 {rating_changed} 部；總數 {old_total:,} → {new_total:,}")
    gh_out = os.environ.get("GITHUB_OUTPUT")
    if gh_out and not dry:
        with open(gh_out, "a", encoding="utf-8") as fh:
            fh.write(f"added_count={len(added)}\nnew_total={new_total}\n")
    if dry:
        print("DRY_RUN：唔寫檔案。"); return
    if not added and not rating_changed:
        print("冇新片、冇評分變化，唔改檔案。"); return
    if rating_changed:
        tmp = MOVIES_PATH.with_suffix(".json.tmp"); tmp.write_text(payload_m, encoding="utf-8")
        os.replace(tmp, MOVIES_PATH)
    if added:
        payload_e = json.dumps(extra_new, ensure_ascii=False, separators=(",",":"))
        tmp = EXTRA_PATH.with_suffix(".json.tmp"); tmp.write_text(payload_e, encoding="utf-8")
        os.replace(tmp, EXTRA_PATH)
        old_fmt, new_fmt = f"{old_total:,}", f"{new_total:,}"
        for path in (INDEX_PATH, README_PATH, MANIFEST_PATH):
            if not path.exists(): continue
            text = path.read_text(encoding="utf-8")
            # README 覆蓋率分子同步加新增數（新片全部有海報+簡介）
            def bump(m):
                num = int(m.group(1).replace(",","")) + len(added)
                return f"{num:,}／{new_fmt}"
            text = re.sub(r"([\d,]+)／" + re.escape(old_fmt), bump, text)
            text = text.replace(old_fmt, new_fmt)
            path.write_text(text, encoding="utf-8")
    print("已寫入更新。")

if __name__ == "__main__":
    main()
