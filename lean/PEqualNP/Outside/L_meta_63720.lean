import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63720

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [2, 2]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [11, 2]⟩, ⟨GateOp.and, [11, 8]⟩, ⟨GateOp.or, [12, 1]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.and, [6, 15]⟩, ⟨GateOp.or, [16, 13]⟩, ⟨GateOp.and, [14, 7]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.and, [6, 5]⟩, ⟨GateOp.or, [19, 5]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16227491 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63720

theorem PEqualNP.Outside.L_meta_63720 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16227491 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63720.witness, PEqualNP.Outside.L_meta_63720.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63720.witness_represents⟩
