import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71934

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 6]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [11, 3]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.and, [14, 13]⟩, ⟨GateOp.or, [15, 5]⟩, ⟨GateOp.or, [16, 2]⟩, ⟨GateOp.or, [6, 14]⟩, ⟨GateOp.and, [18, 17]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561313 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71934

theorem PEqualNP.Outside.L_meta_71934 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561313 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71934.witness, PEqualNP.Outside.L_meta_71934.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71934.witness_represents⟩
