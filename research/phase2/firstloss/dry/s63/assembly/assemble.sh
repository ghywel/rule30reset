#!/bin/zsh
# claudeM5 (S63 assembly, M362, after S62's): lay out the S63 packet before the notebook is built.
# usage: assemble.sh CHECKS OUT_ROOT NAME
#   CHECKS    the directory where portal/checks.py ran on portal/Rule30Submission.lean
#   OUT_ROOT  an existing directory; the packet goes to OUT_ROOT/NAME, which must not exist
# Then: wolframscript -file tools/portal/build_notebook.wl OUT_ROOT/NAME/packet KIT_PIN, where KIT_PIN is a
# kit at 5fb5915 with Rule30PrizeKit and the modules in portal/imports.txt built. Last: claudeM5_seal.py OUT_ROOT/NAME 5fb5915...
set -e
C=${1:A}; P=${2:A}/$3; HERE=${0:A:h}; R=${HERE:h:h:h:h:h:h}
[ ! -e $P ] || { echo "$P exists"; exit 1; }
# the 2.4 MB portal source is kept in the packet only; its digest is in portal/source.sha256
(cd $C && shasum -a 256 -c $HERE/portal/source.sha256)
mkdir -p $P/packet/receipts $P/kit $P/build
cp $C/Rule30Submission.lean $HERE/text/{title,authors,agent,abstract,headlines}.txt $P/packet/
cp $C/check-pin.json $P/packet/receipts/; cp $HERE/portal/checks.txt $HERE/portal/fidelity.txt $P/packet/receipts/
for s in 8192 6144 4096; do cp $C/deep-$s.log $P/packet/receipts/deep-scan-$s.txt; done
cp $R/tools/portal/post.sh $R/tools/portal/post.wl $P/packet/
python3 -I $R/research/phase2/revisions/claudeM5_fill_essay.py $HERE/text/essay-draft.md $P/packet
cp $HERE/kit/*(.) $P/kit/
cp $HERE/assemble.sh $HERE/text/essay-draft.md $HERE/portal/{portal_form.py,checks.py,fidelity.lean,imports.txt,heads_portal.txt,reach.lean,reach_all.txt,source.sha256,bands.py} \
   $R/research/phase2/tensor/s57/assembly/fid_compare.py \
   $R/research/phase2/revisions/claudeM5_fill_essay.py $R/research/phase2/revisions/claudeM5_seal.py $P/build/
echo "assembled $P"
