import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75376

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [2]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.and, [2, 1]⟩, ⟨GateOp.and, [0, 9]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.and, [13, 10]⟩, ⟨GateOp.not, [15]⟩], 16⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33554415 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75376

theorem PEqualNP.Outside.L_meta_75376 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33554415 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75376.witness, PEqualNP.Outside.L_meta_75376.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75376.witness_represents⟩
