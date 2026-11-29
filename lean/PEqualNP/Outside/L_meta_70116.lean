import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70116

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [3]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [4, 15]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [16, 5]⟩, ⟨GateOp.and, [18, 17]⟩, ⟨GateOp.and, [7, 12]⟩, ⟨GateOp.or, [19, 20]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787971 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70116

theorem PEqualNP.Outside.L_meta_70116 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787971 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70116.witness, PEqualNP.Outside.L_meta_70116.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70116.witness_represents⟩
