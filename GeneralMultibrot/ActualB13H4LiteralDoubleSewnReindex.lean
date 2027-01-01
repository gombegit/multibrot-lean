/-  Exact type transport across the old/coherent double-sewn
palette's explicit domain equality. The prefix paths, their real
labels, split times and complete second prefixes are carried by
equality elimination only. No new normalized chart, embedding,
path or registry is selected. -/
module
public import GeneralMultibrot.ActualDLCoherentDoubleSewnPalette
public import GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
public import GeneralMultibrot.ActualDLLaggedPhysicalRecord
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualDLDoubleSewnEmbedding
open GeneralMultibrot.ActualDLDoubleSewnPrefixSeed
open GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
open GeneralMultibrot.ActualDLLaggedPhysicalRecord
namespace GeneralMultibrot.ActualDLDoubleSewnEmbedding
set_option maxHeartbeats 2000000

/-- Reindex the actual C chart from the already chosen coherent
double-sewn palette back to the native source's literal H. Its
physical cap/domain are transported by the exact equalities. -/
def actualNativeDoubleSewnCap
    {Y K Y' B V L:Set ℂ}{R:FilledEnd Y K}{A:FilledEnd Y' B}
    (P:CoherentDoubleSewnPalette R A V L):
    FilledEnd (R.D\R.H ''(K∩L)) (R.H ''B):=
  reindexFilled (by rw[reindexFilled_D,reindexFilled_H,←P.oldCap])
    (by rw[reindexFilled_H]) P.C

@[simp] theorem actualNativeDoubleSewnCap_D
    {Y K Y' B V L:Set ℂ}{R:FilledEnd Y K}{A:FilledEnd Y' B}
    (P:CoherentDoubleSewnPalette R A V L):
    (actualNativeDoubleSewnCap P).D=P.C.D:=by simp[actualNativeDoubleSewnCap]
@[simp] theorem actualNativeDoubleSewnCap_Q
    {Y K Y' B V L:Set ℂ}{R:FilledEnd Y K}{A:FilledEnd Y' B}
    (P:CoherentDoubleSewnPalette R A V L):
    (actualNativeDoubleSewnCap P).Q=P.C.Q:=by simp[actualNativeDoubleSewnCap]
@[simp] theorem actualNativeDoubleSewnCap_H
    {Y K Y' B V L:Set ℂ}{R:FilledEnd Y K}{A:FilledEnd Y' B}
    (P:CoherentDoubleSewnPalette R A V L):
    (actualNativeDoubleSewnCap P).H=P.C.H:=by simp[actualNativeDoubleSewnCap]

/-- Given the native source prefix, move it into the actual named
coherent earlier palette for the record consumer. Dependent path
functions reduce definitionally after substituting the two physical
set equalities. -/
theorem actual_H4_reindex_literal_prefix_family
    {Y Y₀ K K₀ YT KT B L:Set ℂ}
    (hY:Y=Y₀)(hK:K=K₀)(R:FilledEnd Y K)(T:FilledEnd YT KT)
    (I:NestedInclusion R T)
    (C:FilledEnd ((reindexFilled hY hK R).D\(reindexFilled hY hK R).H ''(K₀∩L))
      ((reindexFilled hY hK R).H ''B))
    {r:ℝ}{q:ℂ→ℂ}{TL:Set ℝ}
    {Bphys:Set ℂ}
    (Seed:PrefixSeed (r:=r) (q:=q) (B₀:=Bphys) R T I
      (reindexFilled (show ((reindexFilled hY hK R).D\(reindexFilled hY hK R).H ''(K₀∩L))=
          R.D\R.H ''(K∩L) by rw[reindexFilled_D,reindexFilled_H,←hK])
        (show (reindexFilled hY hK R).H ''B=R.H ''B by rw[reindexFilled_H]) C))
    (G:TL→SelectedLaggedPrefix R T I _ Seed)(J:∀x,LiteralSecondPrefix (G x)):
    ∃Seed':PrefixSeed (r:=r) (q:=q) (B₀:=Bphys)
      (reindexFilled hY hK R) T (reindexNestedInclusion hY hK rfl rfl I) C,
    ∃G':TL→SelectedLaggedPrefix (reindexFilled hY hK R) T
      (reindexNestedInclusion hY hK rfl rfl I) C Seed',
    ∃J':∀x,LiteralSecondPrefix (G' x),
      ∀x,(G' x).x=(G x).x∧(G' x).s=(G x).s∧(G' x).p=(G x).p∧
        (G' x).v=(G x).v∧(J' x).L.τ=(J x).L.τ∧(J' x).L.g=(J x).L.g:=by
  cases hY
  cases hK
  exact ⟨Seed,G,J,fun _=>⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

/-- The same earlier original ring is reindexed to the literal
coherent named original domain, with its exact height unchanged. -/
theorem actual_H4_reindex_original_ring
    {Y K V L B:Set ℂ}(hY:Y=V\L)(A:FilledEnd Y K)
    (H:GeneralMultibrot.ActualJordanRingHeight.RingCoordinates A.D (A.H ''B)):
    ∃H':GeneralMultibrot.ActualJordanRingHeight.RingCoordinates (reindexFilled hY rfl A).D
        ((reindexFilled hY rfl A).H ''B),
      H'.h=H.h∧H'.P=H.P∧H'.theta=H.theta:=by
  cases hY
  exact ⟨H,rfl,rfl,rfl⟩

/-- The index r of the same original rectangle is converted from
its measured D.X to the proved untrimmed width minus two.
All paths and the earlier actual source prefix are unchanged. -/
theorem actual_H4_cast_literal_prefix_width
    {Y K Y' K' Z B B₀:Set ℂ}{R:FilledEnd Y K}{T:FilledEnd Y' K'}
    {I:NestedInclusion R T}{C:FilledEnd Z (R.H ''B)}
    {r r':ℝ}(hr:r=r'){q:ℂ→ℂ}{TL:Set ℝ}
    (Seed:PrefixSeed (r:=r) (q:=q) (B₀:=B₀) R T I C)
    (G:TL→SelectedLaggedPrefix R T I C Seed)(J:∀x,LiteralSecondPrefix (G x)):
    ∃Seed':PrefixSeed (r:=r') (q:=q) (B₀:=B₀) R T I C,
    ∃G':TL→SelectedLaggedPrefix R T I C Seed',
    ∃J':∀x,LiteralSecondPrefix (G' x),
      ∀x,(G' x).x=(G x).x∧(G' x).s=(G x).s∧(G' x).p=(G x).p∧
        (G' x).v=(G x).v∧(J' x).L.τ=(J x).L.τ∧(J' x).L.g=(J x).L.g:=by
  cases hr
  exact ⟨Seed,G,J,fun _=>⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

end GeneralMultibrot.ActualDLDoubleSewnEmbedding
