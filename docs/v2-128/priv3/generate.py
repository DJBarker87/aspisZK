"""Generate the joint replay sources without modifying the PIN-2 model."""
from pathlib import Path
import re
import sys
from layout3 import rank_sources, dimensions, ROOT

def sources():
    raw = rank_sources()
    body = {key:s for key,s in raw.items() if 'namespace V2.ZK' in s}
    from extend import extend
    extend(body, ROOT, dimensions)
    yield from rename(body)

def rename(body):
    def imp(m):
        return "import " + ("Priv3." if m[1].replace(".", "/") in body else "") + m[1]
    for key,text in body.items():
        text = re.sub(r'^(?!import ).+',lambda m: re.sub(r'\bZK\b','ZK3',m[0]),text,flags=re.M)
        text = re.sub(r'^import ([\w.]+)',imp,text,flags=re.M)
        yield "Priv3."+key.replace("/","."), text.replace("ZKOLD","ZK")

if __name__ == "__main__":
    for name,text in sources():
        dest = Path(sys.argv[1])/(name.replace(".","/")+".lean")
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_text(text)
