/- Consume the same native labels used in the zero-inclusive
two-depth choice on the actual completed projected full family.
No new path/label choice after the case decision. -/
module
public import GeneralMultibrot.ActualDLH4CompletedContactRawLabels
public import GeneralMultibrot.ActualDLH4LiteralFullContactFamily
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLDoubleSewnEmbedding
open GeneralMultibrot.ActualDLDoubleSewnPrefixSeed GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualDLDoubleSewnPriorRegistry GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.RectangularTrimming (smoothCurve)
namespace GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
local notation "Ipar"=>Ioo (0:ℝ) 1

theorem actual_H4_native_completed_short_contact_family
    {κ:Type*}{p:ℕ}{V L B:Set ℂ}{K:Fin p→Set ℂ}{i:Fin p}
    {r:ℝ}{q:ℂ→ℂ}{Y' K' B₀:Set ℂ}
    {R:FilledEnd (V\⋃j,K j) (K i)}{T:FilledEnd Y' K'}{I:NestedInclusion R T}
    {C:FilledEnd (R.D\R.H ''(K i∩L)) (R.H ''B)}
    {A:PrefixSeed (r:=r) (q:=q) (B₀:=B₀) R T I C}
    (P:κ→SelectedLaggedPrefix R T I C A)(F:∀j,LiteralSecondPrefix (P j))
    (A₀:FilledEnd (V\L) B)(E:DoubleEmbedding i R C A₀)
    {Bbase Ephys:Set ℂ}
    (Aold:RingCoordinates A₀.D (A₀.H ''Bbase))
    (RA:ReflectedOrdinaryEnd Aold.theta Aold.P Aold.h)
    (Anew:RingCoordinates A₀.D (A₀.H ''Ephys))
    {Jn:ℂ→ℂ}(μ:ℝ→ℝ)(xRaw ηRaw:κ→ℝ){a₀ η₀:ℝ}
    (hSp:∀j,(17<xRaw j-a₀∧μ (ηRaw j)-μ η₀≤xRaw j-a₀+1)∨
      (xRaw j-a₀< -17∧xRaw j-a₀-1≤μ (ηRaw j)-μ η₀))
    (hContact:∀j,Full P F j→
      ∃Z:SpiralCompletedPrefix (T:=A₀.H ''Ephys) Aold RA
        (smoothCurve (E.G∘(F j).L.g) (E.Gd.continuousOn.comp (F j).L.gd.continuousOn (F j).L.gm)),
        Z.x=xRaw j∧∃g ξ:ℝ→ℂ,ContinuousOn g (Icc 0 1)∧
        (∀t∈Ipar,ξ t∈S Anew.h∧g t=Jn (ξ t))∧
        ContactWitness Aold.h Anew.h Jn Z.y (g 0)∧
        Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝 (ηRaw j:ℂ))):
    ∀γ∈smoothProjectedFamily E.Gd (fullSource P F),
      ∃Z:SpiralCompletedPrefix (T:=A₀.H ''Ephys) Aold RA γ,∃g ξ:ℝ→ℂ,∃η:ℝ,
        ContinuousOn g (Icc 0 1)∧(∀t∈Ipar,ξ t∈S Anew.h∧g t=Jn (ξ t))∧
        ContactWitness Aold.h Anew.h Jn Z.y (g 0)∧Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝 (η:ℂ))∧
        ((17<Z.x-a₀∧μ η-μ η₀≤Z.x-a₀+1)∨
          (Z.x-a₀< -17∧Z.x-a₀-1≤μ η-μ η₀)):=by
  apply actual_H4_literal_projected_full_family P F A₀ E
  intro j hj
  obtain ⟨Z,hX,g,ξ,hgc,hPair,hC,hLim⟩:=hContact j hj
  exact ⟨Z,g,ξ,ηRaw j,hgc,hPair,hC,hLim,hX.symm ▸ hSp j⟩

/-- The actual long terminal contact family uses exactly the
subtype of completed full leaves (not a new measurable family).
Its physical endpoints identify all original record terminals. -/
theorem actual_H4_native_completed_long_contact_family
    {κ:Type*}{p:ℕ}{V L B:Set ℂ}{K:Fin p→Set ℂ}{i:Fin p}
    {r:ℝ}{q:ℂ→ℂ}{Y' K' B₀:Set ℂ}
    {R:FilledEnd (V\⋃j,K j) (K i)}{T:FilledEnd Y' K'}{I:NestedInclusion R T}
    {C:FilledEnd (R.D\R.H ''(K i∩L)) (R.H ''B)}
    {A:PrefixSeed (r:=r) (q:=q) (B₀:=B₀) R T I C}
    (P:κ→SelectedLaggedPrefix R T I C A)(F:∀j,LiteralSecondPrefix (P j))
    (A₀:FilledEnd (V\L) B)(E:DoubleEmbedding i R C A₀)
    {Bbase Ephys:Set ℂ}
    (Aold:RingCoordinates A₀.D (A₀.H ''Bbase))
    (RA:ReflectedOrdinaryEnd Aold.theta Aold.P Aold.h)
    (Anew:RingCoordinates A₀.D (A₀.H ''Ephys))
    {Jn:ℂ→ℂ}(μ:ℝ→ℝ)(ηRaw:κ→ℝ){η₀:ℝ}
    (hNear:∀j,|μ (ηRaw j)-μ η₀|≤(18:ℝ))
    (hContact:∀j,Full P F j→
      ∃Z:SpiralCompletedPrefix (T:=A₀.H ''Ephys) Aold RA
        (smoothCurve (E.G∘(F j).L.g) (E.Gd.continuousOn.comp (F j).L.gd.continuousOn (F j).L.gm)),
      ∃y∈Ephys,(P j).v (P j).s=R.H y∧Aold.P (Z.g 1)=A₀.H y∧
      ∃g ξ:ℝ→ℂ,ContinuousOn g (Icc 0 1)∧g 0=Z.g 1∧g 0∈S Aold.h∧
        (∀t∈Ipar,ξ t∈S Anew.h∧g t=Jn (ξ t))∧
        Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝 (ηRaw j:ℂ))):
    ∃Y:{j:κ // Full P F j}→ℂ,∃g ξ:{j:κ // Full P F j}→ℝ→ℂ,
      (∀j,Y j∈Ephys)∧(∀j,(P j.val).v (P j.val).s=R.H (Y j))∧
      (∀j,ContinuousOn (g j) (Icc 0 1)∧
        (∀t∈Ipar,ξ j t∈S Anew.h∧g j t=Jn (ξ j t))∧
        Tendsto (ξ j) (𝓝[>] (0:ℝ)) (𝓝 (ηRaw j.val:ℂ))∧
        g j 0∈S Aold.h∧Aold.P (g j 0)=A₀.H (Y j)∧
        |μ (ηRaw j.val)-μ η₀|≤(18:ℝ)):=by
  classical
  have hPre:∀j:{j:κ // Full P F j},∃y:ℂ,∃g ξ:ℝ→ℂ,
      y∈Ephys∧(P j.val).v (P j.val).s=R.H y∧
      ContinuousOn g (Icc 0 1)∧(∀t∈Ipar,ξ t∈S Anew.h∧g t=Jn (ξ t))∧
      Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝 (ηRaw j.val:ℂ))∧
      g 0∈S Aold.h∧Aold.P (g 0)=A₀.H y∧|μ (ηRaw j.val)-μ η₀|≤(18:ℝ):=by
    intro j
    obtain ⟨Z,y,hy,hV,hY,g,ξ,hgc,hg,hgS,hPair,hLim⟩:=hContact j.val j.property
    exact ⟨y,g,ξ,hy,hV,hgc,hPair,hLim,hgS,(by rw [hg,hY]),hNear j.val⟩
  choose Y g ξ hY hV hC hPair hLim hS hP hBand using hPre
  exact ⟨Y,g,ξ,hY,hV,fun j=>⟨hC j,hPair j,hLim j,hS j,hP j,hBand j⟩⟩

end GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
