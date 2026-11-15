# Status: target not yet established
import json,sys
j=json.load(open(sys.argv[1]));t=j['translated'];print(t.keys())
f=next(f for f in t['fun_decls'] if f and f.get('body'));print(json.dumps(f)[:14000]);print('files',str(t.get('id_to_file'))[:2000])
