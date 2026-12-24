import PopRank100k
import Lean
open Lean Elab Command
partial def collectLocal (env : Environment) (todo : List Name) (seen : NameSet) :
    CommandElabM NameSet := do
  match todo with
  | [] => pure seen
  | n::ns =>
    if seen.contains n then collectLocal env ns seen else
    let seen:=seen.insert n
    match env.getModuleIdxFor? n with
    | none => collectLocal env ns seen
    | some mi =>
      let modName:=env.header.moduleNames[mi.toNat]!
      let ms:=modName.toString
      if ["Mathlib","Lean","Init","Std","Batteries","Aesop","Qq","MathlibExtras","ProofWidgets"].any (fun p=>ms.startsWith p) then
        collectLocal env ns seen
      else
        if let some ci:=env.find? n then
          let rr ← findDeclarationRanges? n
          if let some r:=rr then
            logInfo m!"DEP|{modName}|{n}|{r.range.pos.line}|{r.range.endPos.line}"
          collectLocal env (ci.getUsedConstantsAsSet.toList++ns) seen
        else collectLocal env ns seen
run_cmd
  let e ← getEnv
  let s ← collectLocal e [`SelectionProjection.Certificate.WideGeneral.Chunk100000.finalClaim] {}
  logInfo m!"SEEN {s.size}"
