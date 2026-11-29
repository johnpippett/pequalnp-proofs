import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64386

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [12, 11]⟩, ⟨GateOp.and, [13, 10]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.and, [15, 3]⟩, ⟨GateOp.or, [14, 5]⟩, ⟨GateOp.and, [9, 4]⟩, ⟨GateOp.or, [17, 16]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193635 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64386

theorem PEqualNP.Outside.L_meta_64386 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193635 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64386.witness, PEqualNP.Outside.L_meta_64386.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64386.witness_represents⟩
