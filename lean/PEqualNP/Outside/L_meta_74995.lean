import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74995

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [7, 3]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.not, [5]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.or, [6, 13]⟩], 15⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32738403 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74995

theorem PEqualNP.Outside.L_meta_74995 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32738403 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74995.witness, PEqualNP.Outside.L_meta_74995.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74995.witness_represents⟩
