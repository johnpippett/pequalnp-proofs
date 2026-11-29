import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70315

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 5]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.and, [5, 3]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.and, [13, 11]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [1, 15]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [16, 14]⟩, ⟨GateOp.and, [18, 17]⟩, ⟨GateOp.or, [12, 19]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999328 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70315

theorem PEqualNP.Outside.L_meta_70315 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999328 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70315.witness, PEqualNP.Outside.L_meta_70315.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70315.witness_represents⟩
