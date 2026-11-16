import json,sys
a=json.load(open(sys.argv[1]))["translated"]["options"]; b=json.load(open(sys.argv[2]))["translated"]["options"]
for k in sorted(set(a)|set(b)):
  if a.get(k)!=b.get(k): print(k, json.dumps(a.get(k))[:300], "|", json.dumps(b.get(k))[:300])
