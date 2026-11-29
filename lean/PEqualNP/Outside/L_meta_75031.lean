import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75031

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [8, 3]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.not, [3]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.or, [15, 16]⟩], 17⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32808167 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75031

theorem PEqualNP.Outside.L_meta_75031 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32808167 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75031.witness, PEqualNP.Outside.L_meta_75031.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75031.witness_represents⟩
