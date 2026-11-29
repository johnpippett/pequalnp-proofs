import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75352

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [1, 8]⟩, ⟨GateOp.and, [7, 0]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.and, [9, 2]⟩, ⟨GateOp.or, [14, 1]⟩, ⟨GateOp.not, [5]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.or, [10, 17]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [5, 0]⟩, ⟨GateOp.or, [19, 18]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33541479 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75352

theorem PEqualNP.Outside.L_meta_75352 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33541479 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75352.witness, PEqualNP.Outside.L_meta_75352.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75352.witness_represents⟩
