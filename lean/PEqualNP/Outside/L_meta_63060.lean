import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63060

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.and, [4, 12]⟩, ⟨GateOp.or, [15, 16]⟩], 17⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771104 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63060

theorem PEqualNP.Outside.L_meta_63060 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771104 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63060.witness, PEqualNP.Outside.L_meta_63060.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63060.witness_represents⟩
