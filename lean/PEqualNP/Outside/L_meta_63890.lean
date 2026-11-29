import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63890

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [3, 2]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [9, 13]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.and, [15, 3]⟩, ⟨GateOp.and, [14, 12]⟩, ⟨GateOp.and, [7, 16]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [20, 19]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17079427 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63890

theorem PEqualNP.Outside.L_meta_63890 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17079427 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63890.witness, PEqualNP.Outside.L_meta_63890.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63890.witness_represents⟩
