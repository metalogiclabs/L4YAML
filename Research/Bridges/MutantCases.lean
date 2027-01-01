import Research.Bridges.PublicContent
import Research.Probes
open L4YAML L4YAML.TokenParser
namespace MutantCases

/-- The same observation compares all successful outputs. The last
mutant is the original zero-documents control, including singletons. -/
def mutant (i : Fin 13) (x : String) : Except ScanError LinkRepair.Result :=
  match parseYamlRaw x with
  | .error e => .error e
  | .ok ds =>
    let r := LinkRepair.repair ds
    match i.val with
    | 0 => .ok (LinkRepair.repair (Probe.alter (Probe.select .erase) ds))
    | 1 => .ok (LinkRepair.repair (Probe.alter (Probe.select .first) ds))
    | 2 => .ok (LinkRepair.repair (Probe.alter (Probe.select .second) ds))
    | 3 => .ok (LinkRepair.repair (Probe.alter (Probe.select .swap) ds))
    | 4 => .ok (LinkRepair.repair (Probe.alter (Probe.select .twice) ds))
    | 5 => .ok (LinkRepair.repair (Probe.alter (Probe.select .repeatFirst) ds))
    | 6 => .ok (LinkRepair.repair (Probe.alter (Probe.select .repeatSecond) ds))
    | 7 => .ok (LinkRepair.damage .erase r)
    | 8 => .ok (LinkRepair.damage .moveUse r)
    | 9 => .ok (LinkRepair.damage .redirect r)
    | 10 => .ok (if x = LinkRepair.A then (r.1,[[([.item 2],some [.item 1])]]) else r)
    | 11 => .ok (if x = LinkRepair.A then (r.1,[[([.item 1],some [.item 0])]]) else r)
    | _ => .ok (#[],[])

def sampleFor (i : Fin 13) : String :=
  if i.val < 7 then Probe.sample else if i.val = 12 then "x" else LinkRepair.A

set_option synthInstance.maxSize 4096
def agreesOnSuccess (p : String → Except ScanError LinkRepair.Result) (x : String) : Bool :=
  match LinkRepair.graphParse x, p x with
  | .ok u, .ok v => decide (P1.observe u = P1.observe v)
  | _, _ => true

set_option synthInstance.maxSize 4096 in
theorem witnesses : ∀ i : Fin 13, agreesOnSuccess (mutant i) (sampleFor i) = false := by
  native_decide

theorem reject (i : Fin 13) (law : ∀ x u v, LinkRepair.graphParse x = .ok u →
    mutant i x = .ok v → P1.observe u = P1.observe v) : False := by
  have h := witnesses i
  unfold agreesOnSuccess at h
  cases ha : LinkRepair.graphParse (sampleFor i) with
  | error err => simp [ha] at h
  | ok u =>
    cases hb : mutant i (sampleFor i) with
    | error err => simp [ha,hb] at h
    | ok v => simp [ha,hb,law _ _ _ ha hb] at h
#print axioms reject

end MutantCases
