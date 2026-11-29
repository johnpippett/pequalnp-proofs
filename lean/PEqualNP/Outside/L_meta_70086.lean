import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70086

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.and, [16, 11]⟩, ⟨GateOp.or, [17, 15]⟩], 18⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739490 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70086

theorem PEqualNP.Outside.L_meta_70086 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739490 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70086.witness, PEqualNP.Outside.L_meta_70086.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70086.witness_represents⟩
