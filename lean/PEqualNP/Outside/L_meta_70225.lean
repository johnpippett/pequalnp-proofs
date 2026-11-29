import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70225

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [12, 8]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.and, [14, 13]⟩, ⟨GateOp.or, [13, 10]⟩, ⟨GateOp.or, [16, 0]⟩, ⟨GateOp.or, [15, 11]⟩, ⟨GateOp.and, [17, 18]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803876 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70225

theorem PEqualNP.Outside.L_meta_70225 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803876 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70225.witness, PEqualNP.Outside.L_meta_70225.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70225.witness_represents⟩
