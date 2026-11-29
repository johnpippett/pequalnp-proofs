import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75370

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [6]⟩, ⟨GateOp.and, [10, 3]⟩, ⟨GateOp.and, [8, 0]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [14, 0]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.and, [15, 13]⟩, ⟨GateOp.and, [13, 2]⟩, ⟨GateOp.not, [17]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33553895 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75370

theorem PEqualNP.Outside.L_meta_75370 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33553895 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75370.witness, PEqualNP.Outside.L_meta_75370.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75370.witness_represents⟩
