import json, os, subprocess, sys
D="/home/dombarker/project-offloads/future-version-20261111/sc-x7gates"
c=json.load(open(D+"/x7/runs/0e08c52c3ca/verifier/charon/charon_command.json"))
cmd=[x.replace("src-0e08c52c3ca","src-plant").replace("runs/0e08c52c3ca/verifier/charon/out.llbc","../plant/out.llbc") for x in c["command"]]
cmd=[x.replace(D+"/x7/../plant/out.llbc",D+"/plant/out.llbc") for x in cmd]
i=cmd.index("--dest-file"); cmd[i+1]=D+"/plant/out.llbc"
env=dict(os.environ); env.update(c["env"]); env["CARGO_TARGET_DIR"]=D+"/x7/target/plant"
for k in ("RUSTC_WRAPPER","RUSTC_WORKSPACE_WRAPPER","CARGO_ENCODED_RUSTFLAGS","CHARON_TOOLCHAIN_IS_IN_PATH"): env.pop(k,None)
json.dump(dict(command=cmd,env=c["env"]),open(D+"/plant/charon_command.json","w"),indent=1)
rc=subprocess.run(["/usr/bin/time","-v","-o",D+"/plant/charon.time"]+cmd,cwd=D+"/src-plant",env=env,stdout=open(D+"/plant/charon.log","w"),stderr=subprocess.STDOUT).returncode
print("charon exit",rc)
if rc: sys.exit(rc)
B=D+"/x7/bin"; L=D+"/plant/out.llbc"
with open(D+"/plant/iii-t.txt","w") as f: subprocess.run(["python3","-I",B+"/fv_emit_gate_types.py","iter",L,"aspis_"],stdout=f)
with open(D+"/plant/iv-t.txt","w") as f: subprocess.run(["python3","-I",B+"/fv_emit_gate_types.py","state",L,"aspis_","write_zero_data,write_lamports"],stdout=f)
