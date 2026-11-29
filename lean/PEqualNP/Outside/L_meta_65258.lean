import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65258

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [9, 2]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.and, [9, 3]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [15, 14]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.and, [16, 11]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.or, [19, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19446849 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65258

theorem PEqualNP.Outside.L_meta_65258 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19446849 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65258.witness, PEqualNP.Outside.L_meta_65258.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65258.witness_represents⟩
