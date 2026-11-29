import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65242

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [12, 10]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.or, [14, 13]⟩, ⟨GateOp.or, [7, 15]⟩, ⟨GateOp.and, [18, 17]⟩, ⟨GateOp.and, [16, 11]⟩, ⟨GateOp.or, [20, 19]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19445155 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65242

theorem PEqualNP.Outside.L_meta_65242 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19445155 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65242.witness, PEqualNP.Outside.L_meta_65242.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65242.witness_represents⟩
