import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69972

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.or, [11, 9]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.or, [14, 6]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.and, [16, 4]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [18, 17]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9668673 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_69972

theorem PEqualNP.Outside.L_meta_69972 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9668673 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_69972.witness, PEqualNP.Outside.L_meta_69972.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_69972.witness_represents⟩
