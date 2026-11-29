import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70348

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 7]⟩, ⟨GateOp.or, [7, 1]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [4, 10]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.and, [5, 0]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.or, [15, 13]⟩, ⟨GateOp.or, [14, 4]⟩, ⟨GateOp.and, [18, 16]⟩, ⟨GateOp.or, [17, 19]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15862881 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70348

theorem PEqualNP.Outside.L_meta_70348 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15862881 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70348.witness, PEqualNP.Outside.L_meta_70348.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70348.witness_represents⟩
