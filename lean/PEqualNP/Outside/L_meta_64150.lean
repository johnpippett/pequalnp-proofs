import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64150

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.and, [8, 12]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.or, [5, 2]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.and, [16, 11]⟩, ⟨GateOp.and, [17, 15]⟩, ⟨GateOp.or, [19, 13]⟩, ⟨GateOp.or, [18, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18126946 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64150

theorem PEqualNP.Outside.L_meta_64150 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18126946 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64150.witness, PEqualNP.Outside.L_meta_64150.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64150.witness_represents⟩
