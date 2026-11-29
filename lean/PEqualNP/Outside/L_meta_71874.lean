import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71874

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [7, 0]⟩, ⟨GateOp.and, [7, 2]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [8, 13]⟩, ⟨GateOp.or, [15, 1]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.and, [6, 14]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.or, [18, 21]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20559207 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71874

theorem PEqualNP.Outside.L_meta_71874 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20559207 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71874.witness, PEqualNP.Outside.L_meta_71874.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71874.witness_represents⟩
