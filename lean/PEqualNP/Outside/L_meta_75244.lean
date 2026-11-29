import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75244

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.and, [12, 1]⟩, ⟨GateOp.or, [12, 6]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.and, [15, 13]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.and, [14, 18]⟩, ⟨GateOp.or, [8, 8]⟩, ⟨GateOp.not, [20]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33148397 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75244

theorem PEqualNP.Outside.L_meta_75244 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33148397 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75244.witness, PEqualNP.Outside.L_meta_75244.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75244.witness_represents⟩
