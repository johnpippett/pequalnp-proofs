import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64688

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 1]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.and, [13, 4]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.and, [15, 12]⟩, ⟨GateOp.and, [11, 7]⟩, ⟨GateOp.or, [17, 16]⟩, ⟨GateOp.or, [14, 18]⟩, ⟨GateOp.and, [8, 3]⟩, ⟨GateOp.or, [20, 19]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18321507 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64688

theorem PEqualNP.Outside.L_meta_64688 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18321507 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64688.witness, PEqualNP.Outside.L_meta_64688.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64688.witness_represents⟩
