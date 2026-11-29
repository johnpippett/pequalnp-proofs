import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71886

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.or, [13, 16]⟩], 17⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20559277 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71886

theorem PEqualNP.Outside.L_meta_71886 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20559277 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71886.witness, PEqualNP.Outside.L_meta_71886.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71886.witness_represents⟩
