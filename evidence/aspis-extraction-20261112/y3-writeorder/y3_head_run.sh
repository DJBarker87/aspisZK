#!/bin/bash
# Y3: gate (v) in sequence form on one more Pool emission (the head's own, made by Stream C), and X7's text form for
# the record. Python only, inside ONE fv_slot.sh scope. Reads outside W/y3, writes only W/y3/runs/<label>.
# Usage: y3_head_run.sh <label> <Pool raw dir>
set -u
export PYTHONDONTWRITEBYTECODE=1
W=/home/dombarker/project-offloads/future-version-20261111
B=$W/y3/bin; L=$1; R=$2; O=$W/y3/runs/$L
test ! -e $O || { echo "exists: $O"; exit 2; }
mkdir -p $O
CP=$B/fv_emit_cfg_pool.json; REF=$W/y3/ref/reference-frozen-3d700effcab.json
sha256sum $B/fv_emit_gate_writeorder_seq.py $B/fv_emit_writeseq.py $B/fv_emit_read_after_write.py $B/fv_emit_lean.py \
  $B/fv_emit_gate_writeorder.py $CP $REF $R/*.lean > $O/inputs.sha256
python3 -I $B/fv_emit_gate_writeorder_seq.py $CP $R $REF > $O/v-seq.txt 2>&1; printf 'v-seq\t%s\n' $? >> $O/exits.tsv
python3 -I $B/fv_emit_gate_writeorder.py $CP $R > $O/v-text.txt 2>&1; printf 'v-text\t%s\n' $? >> $O/exits.tsv
cat $O/exits.tsv; grep -h '^gate ' $O/*.txt
