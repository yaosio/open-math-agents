import PopRank100k
import PopRankRoot5
import ExactUpstreamBridge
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
  let s ← collectLocal e [`SelectionProjection.Certificate.WideGeneral.Chunk100000.finalClaim,`SelectionProjection.Certificate.WideGeneral.Chunk145293.finalNo28,`OMA.S_select_8th_of_16.no28_of_checked_root] {}
  logInfo m!"SEEN {s.size}"
  let names := e.constants.fold (init := #[]) fun a n _ => a.push n
  for n in names do
    if let some mi:=e.getModuleIdxFor? n then
      let modName:=e.header.moduleNames[mi.toNat]!
      let ms:=modName.toString
      if !(["Mathlib","Lean","Init","Std","Batteries","Aesop","Qq","MathlibExtras","ProofWidgets"].any (fun p=>ms.startsWith p)) then
        if let some r ← findDeclarationRanges? n then
          logInfo m!"ALL|{modName}|{n}|{r.range.pos.line}|{r.range.endPos.line}|{s.contains n}"
