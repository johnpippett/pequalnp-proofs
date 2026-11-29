import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63244

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [13, 5]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.and, [12, 15]⟩, ⟨GateOp.or, [14, 16]⟩], 17⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999137 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63244

theorem PEqualNP.Outside.L_meta_63244 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999137 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63244.witness, PEqualNP.Outside.L_meta_63244.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63244.witness_represents⟩
