import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63686

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [12, 4]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [13, 3]⟩, ⟨GateOp.or, [14, 11]⟩, ⟨GateOp.and, [15, 16]⟩], 17⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16223328 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63686

theorem PEqualNP.Outside.L_meta_63686 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16223328 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63686.witness, PEqualNP.Outside.L_meta_63686.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63686.witness_represents⟩
