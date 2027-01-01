/-
Private general-degree Multibrot. Actual marked far class transported
under the normalized z^d+c covering. Select the correct outer deck
at one physical point among the genuine d cover sheets. The resulting
two-end square constructs an actual source Arc, and every lifted
target far mark lies in its genuine source far interval. No entire
upper-line identification is substituted for the actual outer end.
-/
module
public import GeneralMultibrot.CanonicalActualOuterDegree
public import GeneralMultibrot.CanonicalActualProperPeripheralLift
public import GeneralMultibrot.CanonicalCrossSurfaceFarMarking
public import GeneralMultibrot.ActualPeriodicLiftCrossingCount

@[expose] public section
open Set Filter Topology Metric Function Complex
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualPeriodicLiftCrossingCount
set_option maxHeartbeats 1800000

lemma actual_upper_axis_neBot (h : ℝ) (hh : 0<h) (x : ℝ) :
    (𝓝[S h] ((x:ℂ)+h*I)).NeBot := by
  let g : ℝ→ℂ := fun t=>(x:ℂ)+(h-t)*I
  have gc : Continuous g := by dsimp [g];fun_prop
  have hlim : Tendsto g (𝓝[>] (0:ℝ)) (𝓝[S h] ((x:ℂ)+h*I)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h := gc.continuousAt (x:=(0:ℝ)) |>.tendsto
      simpa [g] using h.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 (0:ℝ) from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsGT hh] with t ht
      simp [g,S,sub_pos.mpr ht.2,ht.1]
  exact neBot_of_le hlim

/-- True two-end cover square with the genuine outer degree d.
Matching the one actual physical base point fixes the selected
outer-sheet deck. The inverse of the target far class under the
specified inner lift is an actual source far class. -/
theorem actual_cover_inverse_far_class {d : ℕ} (hd : 2≤d) {c : ℂ}
    {ι κ : Type*} {Y Y' : Set ℂ}
    {N : ι→Filter ℂ} {N' : κ→Filter ℂ}
    {P : ι→ℂ→ℂ} {Q : κ→ℂ→ℂ} {h : ι→ℝ} {k : κ→ℝ}
    (HS : Sys Y N P h) (HT : Sys Y' N' Q k)
    (Fm : MapsTo (criticalIter d c) Y Y') (Fc : IsCoveringMap Fm.restrict)
    (hcY : c∉Y')
    (a : Arc Q k) {i o : ι} (hio : i≠o)
    {T R U V : ℂ→ℂ}
    (Td : DifferentiableOn ℂ T (S (h i))) (Rd : DifferentiableOn ℂ R (S (k a.e)))
    (Tm : MapsTo T (S (h i)) (S (k a.e))) (Rm : MapsTo R (S (k a.e)) (S (h i)))
    (Te : ∀ z∈S (h i),Q a.e (T z)=criticalIter d c (P i z))
    (hRT : ∀ z∈S (h i),R (T z)=z) (hTR : ∀ z∈S (k a.e),T (R z)=z)
    (Rup : ∀ x : ℝ,∃ y : ℝ,
      Tendsto R (𝓝[S (k a.e)] ((x:ℂ)+k a.e*I)) (𝓝 ((y:ℂ)+h i*I)))
    (Ud : DifferentiableOn ℂ U (S (h o))) (Vd : DifferentiableOn ℂ V (S (k a.f)))
    (Um : MapsTo U (S (h o)) (S (k a.f))) (Vm : MapsTo V (S (k a.f)) (S (h o)))
    (Ue : ∀ z∈S (h o),Q a.f (U z)=criticalIter d c (P o z))
    (hVU : ∀ z∈S (h o),V (U z)=z) (hUV : ∀ z∈S (k a.f),U (V z)=z)
    (Up : ∀ z∈S (h o),U (z+1)=U z+(d:ℂ))
    (Vlow : ∀ ε>0,∃ δ>0,∀ z∈S (k a.f),z.im<δ→(V z).im<ε)
    (Vlo : ∀ x : ℝ,∃ y : ℝ,Tendsto V (𝓝[S (k a.f)] (x:ℂ)) (𝓝 (y:ℂ))) :
    ∃ j : Fin d,∃ b : Arc P h,b.e=i∧b.f=o∧
      (∀ z∈S (h i),b.T z=V (a.T (T z)+(j.val:ℂ)))∧
      ∀ x∈a.J,∃ y∈b.J,
        Tendsto R (𝓝[S (k a.e)] ((x:ℂ)+k a.e*I)) (𝓝 ((y:ℂ)+h i*I)) := by
  classical
  obtain ⟨ε,hε,hPo⟩ := (HS.af o).inj
  obtain ⟨δ,hδ,hVlow⟩ := Vlow ε hε
  let r := min δ (k a.f)/2
  have hmin : 0<min δ (k a.f) := lt_min hδ (HT.pos _)
  have hr : 0<r := half_pos hmin
  have hrδ : r<δ := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hrk : r<k a.f := (half_lt_self hmin).trans_le (min_le_right _ _)
  let w : ℂ := (r:ℝ)*I
  have hw : w∈S (k a.f) := by simpa [w,S] using ⟨hr,hrk⟩
  let q := a.T' w
  have hq : q∈S (k a.e) := a.L.m' hw
  let z₀ := R q
  have hz₀ : z₀∈S (h i) := Rm hq
  have hqz : T z₀=q := hTR _ hq
  have haz : a.T q=w := a.L.r _ hw
  have hFz : criticalIter d c (P i z₀)=Q a.f w := by
    rw [←Te _ hz₀,hqz,←a.L.c _ hq,haz]
  have hne : Q a.f w≠c := fun he=>hcY (he ▸ (HT.af a.f).maps hw)
  let W : Fin d→ℂ := fun j=>V (w+(j.val:ℂ))
  let v : Fin d→ℂ := fun j=>P o (W j)
  have hW (j : Fin d) : w+(j.val:ℂ)∈S (k a.f) := by
    simpa using CanonicalIdeal.add_mem hw (j.val:ℤ)
  have hWm (j : Fin d) : W j∈S (h o) := Vm (hW j)
  have hWlow (j : Fin d) : (W j).im<ε := hVlow _ (hW j)
    (by simpa [w] using hrδ)
  have hWU (j : Fin d) : U (W j)=w+(j.val:ℂ) := hUV _ (hW j)
  have hUF (j : Fin d) : criticalIter d c (v j)=Q a.f w := by
    dsimp [v]
    rw [←Ue _ (hWm j),hWU j]
    simpa using (HT.af a.f).per hw (j.val:ℤ)
  have hUp : ∀ z∈S (h o),U (z+1)=U z+((d:ℤ):ℂ) := by
    simpa using Up
  have hUInt := actual_peripheral_lift_int_shift hUp
  have hvI : Injective v := by
    intro i j he
    obtain ⟨n,hn⟩ := hPo _ (hWm i) _ (hWm j) (hWlow i) (hWlow j) he
    have hh := congrArg U hn
    rw [hWU j,hUInt _ (hWm i) n,hWU i] at hh
    have hRe := congrArg Complex.re hh
    simp [mul_re] at hRe
    have hEq : (j.val:ℤ)=(i.val:ℤ)+n*(d:ℤ) := by
      exact_mod_cast (show (j.val:ℝ)=(i.val:ℝ)+(n:ℝ)*(d:ℝ) from by linarith)
    have hi0 : (0:ℤ) ≤ (i.val:ℤ) := by omega
    have hj0 : (0:ℤ) ≤ (j.val:ℤ) := by omega
    have hi : (i.val:ℤ)<d := by omega
    have hj : (j.val:ℤ)<d := by omega
    have hM := congrArg (fun m:ℤ=>m%d) hEq
    rw [Int.add_mul_emod_self_right,Int.emod_eq_of_lt hi0 hi,Int.emod_eq_of_lt hj0 hj] at hM
    exact Fin.ext (by omega)
  obtain ⟨j,hj⟩ := actual_d_distinct_fiber_exhaust (by omega) c (Q a.f w) hne v hvI hUF (P i z₀) hFz
  let B : ℂ→ℂ := fun z=>V (a.T (T z)+(j.val:ℂ))
  let B' : ℂ→ℂ := fun w=>R (a.T' (U w-(j.val:ℂ)))
  have hshift : MapsTo (fun z:ℂ=>z+(j.val:ℂ)) (S (k a.f)) (S (k a.f)) :=
    fun z hz=>by simpa using CanonicalIdeal.add_mem hz (j.val:ℤ)
  have hunshift : MapsTo (fun z:ℂ=>z-(j.val:ℂ)) (S (k a.f)) (S (k a.f)) :=
    fun z hz=>by simpa [sub_eq_add_neg] using CanonicalIdeal.add_mem hz (-(j.val:ℤ))
  have Bm : MapsTo B (S (h i)) (S (h o)) := Vm.comp (hshift.comp (a.L.m.comp Tm))
  have B'm : MapsTo B' (S (h o)) (S (h i)) := Rm.comp (a.L.m'.comp (hunshift.comp Um))
  have Bd : DifferentiableOn ℂ B (S (h i)) :=
    Vd.comp ((a.L.d.comp Td Tm).add_const (j.val:ℂ)) (hshift.comp (a.L.m.comp Tm))
  have B'd : DifferentiableOn ℂ B' (S (h o)) :=
    Rd.comp (a.L.d'.comp (Ud.sub_const (j.val:ℂ)) (hunshift.comp Um)) (a.L.m'.comp (hunshift.comp Um))
  have hB'B : ∀ z∈S (h i),B' (B z)=z := by
    intro z hz
    dsimp [B',B]
    rw [hUV _ (hshift (a.L.m (Tm hz))),add_sub_cancel_right,a.L.l _ (Tm hz),hRT _ hz]
  have hBB' : ∀ w∈S (h o),B (B' w)=w := by
    intro w hw
    dsimp [B,B']
    rw [hTR _ (a.L.m' (hunshift (Um hw))),a.L.r _ (hunshift (Um hw)),sub_add_cancel,hVU _ hw]
  have hBbase : P o (B z₀)=P i z₀ := by
    dsimp [B]
    rw [hqz,haz]
    exact hj
  have hBF : ∀ z∈S (h i),criticalIter d c (P o (B z))=criticalIter d c (P i z) := by
    intro z hz
    dsimp [B]
    rw [←Ue _ (Bm hz),hUV _ (hshift (a.L.m (Tm hz)))]
    have hp := (HT.af a.f).per (a.L.m (Tm hz)) (j.val:ℤ)
    push_cast at hp
    rw [hp,a.L.c _ (Tm hz),Te _ hz]
  have hB : ∀ z∈S (h i),P o (B z)=P i z := by
    have : PreconnectedSpace (S (h i)) :=
      isPreconnected_iff_preconnectedSpace.mp (convex_S _).isPreconnected
    let g₁ : S (h i)→Y := fun z=>⟨P o (B z),(HS.af o).maps (Bm z.2)⟩
    let g₂ : S (h i)→Y := fun z=>⟨P i z,(HS.af i).maps z.2⟩
    have hg₁ : Continuous g₁ :=
      (continuousOn_iff_continuous_domRestrict.mp ((HS.af o).diff.continuousOn.comp Bd.continuousOn Bm)).subtype_mk _
    have hg₂ : Continuous g₂ :=
      (continuousOn_iff_continuous_domRestrict.mp (HS.af i).diff.continuousOn).subtype_mk _
    have hcomp : Fm.restrict∘g₁=Fm.restrict∘g₂ := funext fun z=>Subtype.ext (hBF _ z.2)
    have hh := Fc.eq_of_comp_eq hg₁ hg₂ hcomp ⟨z₀,hz₀⟩ (Subtype.ext hBbase)
    intro z hz
    exact congrArg Subtype.val (congrFun hh ⟨z,hz⟩)
  let L : Lift (P i) (P o) (h i) (h o) B B' := ⟨Bd,Bm,B'd,B'm,hB'B,hBB',hB⟩
  have hN : Nt (h i) (h o) B := (HS.dich L).resolve_right fun hh=>hio hh.1
  let b : Arc P h := ⟨i,o,B,B',L,hN⟩
  refine ⟨j,b,rfl,rfl,fun _ _=>rfl,?_⟩
  intro x hx
  obtain ⟨_,_,_,_,C⟩ := HT.cf a.L a.N
  obtain ⟨y,hy⟩ := C.lim_up a.L.m hx
  obtain ⟨v,hv⟩ := Vlo (y+(j.val:ℝ))
  obtain ⟨u,hu⟩ := Rup x
  obtain ⟨r,_,_,hrm,hrl,hrback⟩ := actual_far_boundary_both HS b
  have hShiftLim : Tendsto (fun z=>a.T z+(j.val:ℂ))
      (𝓝[S (k a.e)] ((x:ℂ)+k a.e*I))
      (𝓝[S (k a.f)] ((y+(j.val:ℝ):ℝ):ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [ofReal_add,ofReal_natCast] using hy.add_const (j.val:ℂ)
    · exact eventually_mem_nhdsWithin.mono (fun _ hz=>hshift (a.L.m hz))
  have hBComp : Tendsto (B∘R) (𝓝[S (k a.e)] ((x:ℂ)+k a.e*I))
      (𝓝[S (h o)] (v:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · refine (hv.comp hShiftLim).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      change V (a.T z+(j.val:ℂ))=B (R z)
      unfold B
      rw [hTR _ hz]
    · exact eventually_mem_nhdsWithin.mono fun _ hz=>Bm (Rm hz)
  have hU := ((hrl v).mono_right nhdsWithin_le_nhds).comp hBComp
  have hR' : Tendsto R (𝓝[S (k a.e)] ((x:ℂ)+k a.e*I))
      (𝓝 ((r v:ℂ)+h i*I)) := by
    refine hU.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    change B' (B (R z))=R z
    exact hB'B _ (Rm hz)
  letI := actual_upper_axis_neBot (k a.e) (HT.pos _) x
  have hEq := tendsto_nhds_unique hu hR'
  have hRe := congrArg Complex.re hEq
  have hur : u=r v := by simpa using hRe
  refine ⟨u,?_,hu⟩
  rw [hur]
  exact hrm (mem_univ _)

end GeneralMultibrot.CanonicalFullContinuum
