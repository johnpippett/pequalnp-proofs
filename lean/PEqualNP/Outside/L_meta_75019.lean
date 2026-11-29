import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75019

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [7, 2]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.and, [6, 13]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [4, 17]⟩], 18⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32805987 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75019

theorem PEqualNP.Outside.L_meta_75019 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32805987 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75019.witness, PEqualNP.Outside.L_meta_75019.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75019.witness_represents⟩
