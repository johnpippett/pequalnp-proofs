import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70288

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [6, 12]⟩, ⟨GateOp.or, [15, 13]⟩, ⟨GateOp.or, [15, 7]⟩, ⟨GateOp.or, [11, 16]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [17, 14]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.and, [18, 21]⟩, ⟨GateOp.or, [6, 1]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12952805 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70288

theorem PEqualNP.Outside.L_meta_70288 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12952805 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70288.witness, PEqualNP.Outside.L_meta_70288.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70288.witness_represents⟩
