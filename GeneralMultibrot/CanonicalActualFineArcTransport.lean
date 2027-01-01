/-
Private general-degree Multibrot. ACTUAL source fine horizontal
flower Arc is already known from its original essential piece. Its
two chosen true peripheral covering lifts therefore determine the
unique target Arc by conjugation. This works at arbitrary inner
holes, including critical inverse island degree d and ordinary
islands degree 1, without assuming d outer sheets at the far hole.
Both low collars prevent collapse to a peripheral target return.
Exact inverse far-mark limits retain the source class of any target
marked representative subsequently lifted back.
-/
module
public import GeneralMultibrot.CanonicalActualCoverFarClass
public import GeneralMultibrot.CanonicalActualMarkRayCoverTransport

@[expose] public section
open Set Filter Topology Metric Function Complex
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
set_option maxHeartbeats 1800000

/-- Transport the genuine nontrivial source flower Arc through TWO
actual physical covering equivalences. If both target holes coincide,
noncollapse follows from true uniform forward and inverse low limits
and the source Nt disjointness, not an assumed graph homotopy. -/
theorem actual_fine_nontrivial_arc_transport {ι κ : Type*} {Y Y' : Set ℂ}
    {N : ι→Filter ℂ} {N' : κ→Filter ℂ}
    {P : ι→ℂ→ℂ} {Q : κ→ℂ→ℂ} {h : ι→ℝ} {k : κ→ℝ}
    (HS : Sys Y N P h) (HT : Sys Y' N' Q k)
    (a : Arc P h) {i j : κ} {F T R U V : ℂ→ℂ}
    (Td : DifferentiableOn ℂ T (S (h a.e))) (Rd : DifferentiableOn ℂ R (S (k i)))
    (Tm : MapsTo T (S (h a.e)) (S (k i))) (Rm : MapsTo R (S (k i)) (S (h a.e)))
    (Te : ∀ z∈S (h a.e),Q i (T z)=F (P a.e z))
    (RT : ∀ z∈S (h a.e),R (T z)=z) (TR : ∀ z∈S (k i),T (R z)=z)
    (Tlow : ∀ ε>0,∃ δ>0,∀ z∈S (h a.e),z.im<δ→(T z).im<ε)
    (Rup : ∀ x : ℝ,∃ y : ℝ,Tendsto R (𝓝[S (k i)] ((x:ℂ)+k i*I))
      (𝓝 ((y:ℂ)+h a.e*I)))
    (Ud : DifferentiableOn ℂ U (S (h a.f))) (Vd : DifferentiableOn ℂ V (S (k j)))
    (Um : MapsTo U (S (h a.f)) (S (k j))) (Vm : MapsTo V (S (k j)) (S (h a.f)))
    (Ue : ∀ z∈S (h a.f),Q j (U z)=F (P a.f z))
    (VU : ∀ z∈S (h a.f),V (U z)=z) (UV : ∀ z∈S (k j),U (V z)=z)
    (Vlow : ∀ ε>0,∃ δ>0,∀ z∈S (k j),z.im<δ→(V z).im<ε)
    (Vlo : ∀ x : ℝ,∃ y : ℝ,Tendsto V (𝓝[S (k j)] (x:ℂ)) (𝓝 (y:ℂ))) :
    ∃ b : Arc Q k,b.e=i∧b.f=j∧
      (∀ z∈S (h a.e),b.T (T z)=U (a.T z))∧
      ∀ x∈b.J,∃ y∈a.J,Tendsto R (𝓝[S (k b.e)] ((x:ℂ)+k b.e*I))
        (𝓝 ((y:ℂ)+h a.e*I)) := by
  let B : ℂ→ℂ := U∘a.T∘R
  let B' : ℂ→ℂ := T∘a.T'∘V
  have Bm : MapsTo B (S (k i)) (S (k j)) := Um.comp (a.L.m.comp Rm)
  have B'm : MapsTo B' (S (k j)) (S (k i)) := Tm.comp (a.L.m'.comp Vm)
  have Bd : DifferentiableOn ℂ B (S (k i)) := Ud.comp (a.L.d.comp Rd Rm) (a.L.m.comp Rm)
  have B'd : DifferentiableOn ℂ B' (S (k j)) := Td.comp (a.L.d'.comp Vd Vm) (a.L.m'.comp Vm)
  have BB' : ∀ z∈S (k i),B' (B z)=z := by
    intro z hz;dsimp [B,B']
    rw [VU _ (a.L.m (Rm hz)),a.L.l _ (Rm hz),TR _ hz]
  have B'B : ∀ z∈S (k j),B (B' z)=z := by
    intro z hz;dsimp [B,B']
    rw [RT _ (a.L.m' (Vm hz)),a.L.r _ (Vm hz),UV _ hz]
  have BC : ∀ z∈S (k i),Q j (B z)=Q i z := by
    intro z hz;dsimp [B]
    rw [Ue _ (a.L.m (Rm hz)),a.L.c _ (Rm hz),←Te _ (Rm hz),TR _ hz]
  let L : Lift (Q i) (Q j) (k i) (k j) B B' := ⟨Bd,Bm,B'd,B'm,BB',B'B,BC⟩
  have hNon : Nt (k i) (k j) B := by
    rcases HT.dich L with hn|⟨he,n,hDeck⟩
    · exact hn
    · obtain ⟨η,hη,hVl⟩ := Vlow (h a.f/2) (half_pos (HS.pos a.f))
      obtain ⟨δ,hδ,hTl⟩ := Tlow η hη
      let r := min δ (h a.e/2)/2
      have hmin : 0<min δ (h a.e/2) := lt_min hδ (half_pos (HS.pos _))
      have hr : 0<r := half_pos hmin
      have hrδ : r<δ := (half_lt_self hmin).trans_le (min_le_left _ _)
      have hrh : r<h a.e/2 := (half_lt_self hmin).trans_le (min_le_right _ _)
      let z : ℂ := (r:ℂ)*I
      have hz : z∈S (h a.e) := by simpa [z,S] using ⟨hr,hrh.trans (half_lt_self (HS.pos _))⟩
      have hzL : (T z).im<η := hTl _ hz (by simpa [z] using hrδ)
      have hBT : B (T z)=U (a.T z) := by dsimp [B];rw [RT _ hz]
      have hBim : (U (a.T z)).im<η := by
        rw [←hBT,hDeck _ (Tm hz)]
        simpa using hzL
      have hFalse : (a.T z).im<h a.f/2 := by
        have hv := hVl _ (Um (a.L.m hz)) hBim
        rwa [VU _ (a.L.m hz)] at hv
      exact False.elim (a.N z (by simpa [z,S] using ⟨hr,hrh⟩)
        ⟨(a.L.m hz).1,hFalse⟩)
  let b : Arc Q k := ⟨i,j,B,B',L,hNon⟩
  refine ⟨b,rfl,rfl,fun z hz=>by change B (T z)=U (a.T z);dsimp [B];rw [RT _ hz],?_⟩
  intro x hx
  obtain ⟨_,_,_,_,C⟩ := HT.cf b.L b.N
  obtain ⟨v,hv⟩ := C.lim_up b.L.m hx
  obtain ⟨w,hw⟩ := Vlo v
  obtain ⟨y,hy⟩ := Rup x
  obtain ⟨r,_,_,hrm,hrl,_⟩ := actual_far_boundary_both HS a
  have hBlim : Tendsto B (𝓝[S (k i)] ((x:ℂ)+k i*I)) (𝓝[S (k j)] (v:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hv,eventually_mem_nhdsWithin.mono fun _ hz=>Bm hz⟩
  have hC : Tendsto (a.T∘R) (𝓝[S (k i)] ((x:ℂ)+k i*I)) (𝓝[S (h a.f)] (w:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · refine (hw.comp hBlim).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      change V (B z)=a.T (R z)
      dsimp [B];rw [VU _ (a.L.m (Rm hz))]
    · exact eventually_mem_nhdsWithin.mono fun _ hz=>a.L.m (Rm hz)
  have hU := ((hrl w).mono_right nhdsWithin_le_nhds).comp hC
  have hR' : Tendsto R (𝓝[S (k i)] ((x:ℂ)+k i*I))
      (𝓝 ((r w:ℂ)+h a.e*I)) := by
    refine hU.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    change a.T' (a.T (R z))=R z
    exact a.L.l _ (Rm hz)
  letI := actual_upper_axis_neBot (k i) (HT.pos _) x
  have hEq := tendsto_nhds_unique hy hR'
  have he : y=r w := by simpa using congrArg Complex.re hEq
  exact ⟨y,he.symm ▸ hrm (mem_univ _),hy⟩

end GeneralMultibrot.CanonicalFullContinuum
