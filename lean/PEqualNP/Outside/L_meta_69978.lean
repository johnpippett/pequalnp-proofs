import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69978

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.and, [10, 3]⟩, ⟨GateOp.or, [12, 4]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.or, [14, 8]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.or, [6, 16]⟩, ⟨GateOp.and, [18, 0]⟩, ⟨GateOp.and, [18, 17]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9669698 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_69978

theorem PEqualNP.Outside.L_meta_69978 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9669698 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_69978.witness, PEqualNP.Outside.L_meta_69978.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_69978.witness_represents⟩
