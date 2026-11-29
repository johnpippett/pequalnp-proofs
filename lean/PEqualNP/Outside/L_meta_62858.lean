import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62858

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [10, 2]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.and, [13, 12]⟩, ⟨GateOp.or, [13, 1]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [15, 10]⟩, ⟨GateOp.and, [17, 11]⟩, ⟨GateOp.or, [18, 14]⟩, ⟨GateOp.and, [7, 16]⟩, ⟨GateOp.or, [19, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10786979 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62858

theorem PEqualNP.Outside.L_meta_62858 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10786979 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62858.witness, PEqualNP.Outside.L_meta_62858.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_62858.witness_represents⟩
