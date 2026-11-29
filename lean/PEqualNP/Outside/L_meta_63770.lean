import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63770

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.and, [11, 7]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.or, [10, 2]⟩, ⟨GateOp.and, [14, 8]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [16, 6]⟩], 17⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16231651 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63770

theorem PEqualNP.Outside.L_meta_63770 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16231651 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63770.witness, PEqualNP.Outside.L_meta_63770.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63770.witness_represents⟩
