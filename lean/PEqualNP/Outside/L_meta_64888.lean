import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64888

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.and, [11, 4]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.and, [8, 13]⟩, ⟨GateOp.and, [12, 15]⟩, ⟨GateOp.or, [14, 17]⟩, ⟨GateOp.and, [5, 3]⟩, ⟨GateOp.or, [18, 16]⟩, ⟨GateOp.or, [19, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331910 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64888

theorem PEqualNP.Outside.L_meta_64888 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331910 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64888.witness, PEqualNP.Outside.L_meta_64888.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64888.witness_represents⟩
