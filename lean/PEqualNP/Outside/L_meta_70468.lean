import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70468

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [4, 1]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [12, 7]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.and, [15, 13]⟩, ⟨GateOp.and, [16, 10]⟩, ⟨GateOp.or, [0, 14]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.and, [19, 5]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.or, [20, 5]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16065761 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70468

theorem PEqualNP.Outside.L_meta_70468 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16065761 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70468.witness, PEqualNP.Outside.L_meta_70468.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70468.witness_represents⟩
