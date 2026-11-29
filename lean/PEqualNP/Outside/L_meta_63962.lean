import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63962

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [9, 3]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [4, 16]⟩, ⟨GateOp.and, [17, 13]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17145057 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63962

theorem PEqualNP.Outside.L_meta_63962 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17145057 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63962.witness, PEqualNP.Outside.L_meta_63962.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63962.witness_represents⟩
