import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75238

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.or, [12, 11]⟩, ⟨GateOp.and, [2, 13]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.not, [17]⟩], 18⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33148333 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75238

theorem PEqualNP.Outside.L_meta_75238 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33148333 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75238.witness, PEqualNP.Outside.L_meta_75238.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75238.witness_represents⟩
