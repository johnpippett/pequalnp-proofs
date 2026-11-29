import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63870

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.or, [8, 0]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.and, [18, 17]⟩, ⟨GateOp.or, [16, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17078403 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63870

theorem PEqualNP.Outside.L_meta_63870 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17078403 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63870.witness, PEqualNP.Outside.L_meta_63870.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63870.witness_represents⟩
