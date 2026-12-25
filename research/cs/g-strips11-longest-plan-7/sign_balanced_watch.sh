#!/bin/bash
set -u
runshard() {
 local i="$1" a=$((7056*$1)) b=$((7056*($1+1)))
 [ ! -e answer-prefix-beam.txt ] || return 0
 timeout --signal=TERM --kill-after=10s 360s ./sign_profile_topology_balanced paper-base.rules 0 1 51 0 "$a" "$b" > "sign-balanced-paper-shard$i.log" 2>&1
 echo "shard $i status $? $(date -u)" 
}
waitdone() {
 local file="$1"
 for ((t=0;t<180;t++)); do
  [ ! -e answer-prefix-beam.txt ] || return 1
  grep -q '^DONE ' "$file" && return 0
  sleep 5
 done
 return 1
}
( if waitdone sign-any-lift49-scheduler.log; then runshard 1 & runshard 2 & wait; fi ) &
( if waitdone sign-any-paper-scheduler.log; then runshard 3 & runshard 4 & runshard 5 & runshard 6 & runshard 7 & wait; fi ) &
wait
echo "DONE $(date -u)"
