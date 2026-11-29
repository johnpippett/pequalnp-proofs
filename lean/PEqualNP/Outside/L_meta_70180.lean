import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70180

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.or, [8, 5]⟩, ⟨GateOp.and, [10, 6]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.and, [12, 15]⟩, ⟨GateOp.and, [13, 4]⟩, ⟨GateOp.or, [14, 17]⟩, ⟨GateOp.or, [18, 16]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768992 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70180

theorem PEqualNP.Outside.L_meta_70180 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768992 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70180.witness, PEqualNP.Outside.L_meta_70180.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70180.witness_represents⟩
