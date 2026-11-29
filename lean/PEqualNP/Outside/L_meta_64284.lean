import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64284

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [12, 10]⟩, ⟨GateOp.and, [17, 16]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.or, [18, 13]⟩, ⟨GateOp.or, [19, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18161861 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64284

theorem PEqualNP.Outside.L_meta_64284 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18161861 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64284.witness, PEqualNP.Outside.L_meta_64284.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64284.witness_represents⟩
