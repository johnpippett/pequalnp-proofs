import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74983

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [7, 3]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.and, [13, 6]⟩, ⟨GateOp.or, [4, 14]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [11, 15]⟩], 17⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32672865 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74983

theorem PEqualNP.Outside.L_meta_74983 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32672865 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74983.witness, PEqualNP.Outside.L_meta_74983.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74983.witness_represents⟩
