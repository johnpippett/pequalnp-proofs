import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75310

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.and, [11, 7]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.or, [9, 2]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.and, [11, 15]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [17, 19]⟩, ⟨GateOp.and, [12, 9]⟩, ⟨GateOp.or, [12, 9]⟩, ⟨GateOp.and, [14, 14]⟩, ⟨GateOp.or, [22, 4]⟩, ⟨GateOp.or, [24, 1]⟩, ⟨GateOp.not, [20]⟩], 26⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33349099 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75310

theorem PEqualNP.Outside.L_meta_75310 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33349099 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75310.witness, PEqualNP.Outside.L_meta_75310.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75310.witness_represents⟩
