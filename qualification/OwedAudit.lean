import Tests.Guards.Proofs.OwedSeedClosure
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedSeedClosure
def seedControl (s : String) (cs : List Char) : Bool :=
  let p := scanSeed s
  (surf s p).chars == cs &&
  (surf s p).col == 0 &&
  p.flowLevel == 0 &&
  (levelsOf p).isEmpty &&
  parkOf p == .streamStart &&
  !decide (Pending p)
#guard seedControl "" []
#guard seedControl "a" ['a']
#guard seedControl "\uFEFF" []
#guard seedControl "\uFEFFa" ['a']
#guard seedControl "\uFEFF---\n" "---\n".toList
#guard seedControl "é" ['é']
#guard seedControl "\uFEFFé" ['é']
#guard seedControl "\n# a\n---\n" "\n# a\n---\n".toList
example : Owed "" (scanSeed "") := owed_seed_all "" ⟨[],traceOf_empty⟩
example : TraceOf "\uFEFF" [] :=
  ⟨0, .single _ _ _ _ [] [] (.bom [] 0 ⟨[],0⟩ (.nil _)) (.none _) (.nil _)⟩
example : Owed "\uFEFF" (scanSeed "\uFEFF") :=
  owed_seed_all "\uFEFF" ⟨[],⟨0, .single _ _ _ _ [] [] (.bom [] 0 ⟨[],0⟩ (.nil _)) (.none _) (.nil _)⟩⟩
#print axioms owed_seed_all
#eval L4YAML.Tests.Guards.OwedStepSplit.expectedLeaves
