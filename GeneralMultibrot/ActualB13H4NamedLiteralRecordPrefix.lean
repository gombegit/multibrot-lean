/-  The common named double-sewn actual palette receives the same
original selected prefix family and middle. All coordinate changes
are equality transports in physical domain/index types. This is the
typed downstream bridge used by the true short/long record
consumers, including the same actual base endpoint and split
parameter. -/
module
public import GeneralMultibrot.ActualB13H4LiteralDoubleSewnReindex
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualDLDoubleSewnEmbedding GeneralMultibrot.ActualDLDoubleSewnPrefixSeed
open GeneralMultibrot.ActualDLDoubleSewnPriorRegistry GeneralMultibrot.ActualDLLaggedPhysicalRecord
namespace GeneralMultibrot.ActualDLDoubleSewnEmbedding
set_option maxHeartbeats 2400000

theorem actual_H4_named_literal_record_prefix
    {Y K Y' B V L YT KT B₀:Set ℂ}{R:FilledEnd Y K}{A:FilledEnd Y' B}
    (Pal:CoherentDoubleSewnPalette R A V L)(T:FilledEnd YT KT)(I:NestedInclusion R T)
    {ι κ:Type*}{YS YC:Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    {a:Arc P h}{b:Arc Q k}{F:ℂ→ℂ}
    (C₁:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    {HT:Sys YC N' Q k}(M:MarkedFlower HT b)
    {r:ℝ}(hr:r=M.R.W-2){q:ℂ→ℂ}(TL:Set ℝ)
    (Seed:PrefixSeed (r:=r) (q:=q) (B₀:=B₀) R T I (actualNativeDoubleSewnCap Pal))
    (G:TL→SelectedLaggedPrefix R T I (actualNativeDoubleSewnCap Pal) Seed)
    (hG:∀x,(G x).x=x.val)
    (J:∀x,LiteralSecondPrefix (G x))
    (Mid:∀x,LiteralLaggedMiddle (N:=N) (YS:=YS) (v:=(G x).v) C₁ M (G x).s):
    let R':=reindexFilled Pal.oldDomain Pal.oldCap R
    let I':=reindexNestedInclusion Pal.oldDomain Pal.oldCap rfl rfl I
    ∃Seed':PrefixSeed (r:=M.R.W-2) (q:=q) (B₀:=B₀) R' T I' Pal.C,
    ∃G':TL→SelectedLaggedPrefix R' T I' Pal.C Seed',
      (∀x,(G' x).x=x.val)∧
      (∀x,(G' x).p∈B₀)∧
      ∃J':∀x,LiteralSecondPrefix (G' x),
      ∃Mid':∀x,LiteralLaggedMiddle (N:=N) (YS:=YS) (v:=(G' x).v) C₁ M (G' x).s,
        ∀x,(G' x).x=(G x).x∧(G' x).s=(G x).s∧(G' x).p=(G x).p∧
          (G' x).v=(G x).v∧(J' x).L.τ=(J x).L.τ∧(J' x).L.g=(J x).L.g:=by
  intro R' I'
  obtain ⟨S₁,G₁,J₁,h₁⟩:=actual_H4_reindex_literal_prefix_family Pal.oldDomain Pal.oldCap R T I
    Pal.C Seed G J
  obtain ⟨S₂,G₂,J₂,h₂⟩:=actual_H4_cast_literal_prefix_width hr S₁ G₁ J₁
  have hExact(x:TL):(G₂ x).x=(G x).x∧(G₂ x).s=(G x).s∧(G₂ x).p=(G x).p∧
      (G₂ x).v=(G x).v∧(J₂ x).L.τ=(J x).L.τ∧(J₂ x).L.g=(J x).L.g:=by
    obtain ⟨a₁,b₁,c₁,d₁,e₁,f₁⟩:=h₁ x
    obtain ⟨a₂,b₂,c₂,d₂,e₂,f₂⟩:=h₂ x
    exact ⟨a₂.trans a₁,b₂.trans b₁,c₂.trans c₁,d₂.trans d₁,e₂.trans e₁,f₂.trans f₁⟩
  have M₂(x:TL):LiteralLaggedMiddle (N:=N) (YS:=YS) (v:=(G₂ x).v) C₁ M (G₂ x).s:=by
    rw[(hExact x).2.2.2.1,(hExact x).2.1]
    exact Mid x
  exact ⟨S₂,G₂,fun x=>(hExact x).1.trans (hG x),fun x=>(G₂ x).hp,J₂,M₂,hExact⟩

end GeneralMultibrot.ActualDLDoubleSewnEmbedding
