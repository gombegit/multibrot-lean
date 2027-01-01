/-
The actual source peripheral deck degree cannot exceed the
finite physical return multiplicity, even when the entire
universal cover has additional nonperipheral decks. Select all
representatives in one true LOW source collar, where the exact
integer fibers are known. This gives the direct width comparison
for different actual preimage bush components.
-/
module
public import GeneralMultibrot.CanonicalActualPeripheralCoverLift
public import GeneralMultibrot.CanonicalReflectedPeripheralCover
public import GeneralMultibrot.ActualAnnularHeightDegree

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualAnnularHeightDegree
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1700000

/-- The true peripheral index is bounded by actual finite physical
fibers, using only local source AF.injectivity rather than a
false global integer-fiber assumption on the multi-hole cover. -/
theorem actual_peripheral_degree_le_physical_fibers {Y Y':Set ℂ}{N N':Filter ℂ}
    {P Q F θ θ':ℂ→ℂ}{h k:ℝ}(A:UniversalEnd Y N θ P h)(B:UniversalEnd Y' N' θ' Q k)
    (hY:IsOpen Y)(Fd:DifferentiableOn ℂ F Y)(Fn:∀z∈Y,deriv F z≠0)
    (M:MapsTo F Y Y')(hCover:IsCoveringMap M.restrict)
    (hEnd:∀O∈N',∃δ>0,∀z∈S h,z.im<δ→F (P z)∈O)
    {D:ℕ}(hFib:∀w∈Y',({z:ℂ|z∈Y∧F z=w}:Set ℂ).Finite∧
      {z:ℂ|z∈Y∧F z=w}.ncard≤D):
    ∃e:ℤ,0<e∧e.toNat≤D∧(e:ℝ)*h=k:=by
  obtain ⟨T,R,e,he,Td,Rd,Tm,Rm,Te,Re,RT,TR,Tp,Tlow⟩:=
    actual_cover_low_peripheral_equiv A.af B hY Fd Fn M hCover hEnd
  have Ti:InjOn T (S h):=fun z hz w hw heq=>by rw [←RT _ hz,←RT _ hw,heq]
  obtain ⟨G,b,Gc,Gd,Gi,GE,Gneg,bc,bm,bp,Gax,blow⟩:=
    actual_reflected_peripheral_boundary A.af.h_pos he Td Tm Ti Tp Tlow
  have hbs:=actual_periodic_real_cover_surjective he bc bp
  have Rlo:∀x:ℝ,∃y:ℝ,Tendsto R (𝓝[S k] (x:ℂ)) (𝓝 (y:ℂ)):=by
    intro x
    obtain ⟨y,hy⟩:=hbs x
    refine ⟨y,?_⟩
    simpa [hy] using (actual_reflected_cover_inverse_mark (k:=k)
      A.af.h_pos RT Gd Gi GE Gneg Gax y)
  have Rper:=actual_peripheral_reverse_deck Tm Rm RT TR Tp
  have Rlow:=actual_reflected_inverse_low (h:=h) he Rper Rlo
  obtain ⟨ε,hε,hInj⟩:=A.af.inj
  obtain ⟨δ,hδ,hLow⟩:=Rlow ε hε
  let r:=min δ k/2
  have hr:0<r:=half_pos (lt_min hδ B.af.h_pos)
  have hrδ:r<δ:=(half_lt_self (lt_min hδ B.af.h_pos)).trans_le (min_le_left _ _)
  have hrk:r<k:=(half_lt_self (lt_min hδ B.af.h_pos)).trans_le (min_le_right _ _)
  let w:ℂ:=(r:ℂ)*I
  have hw:w∈S k:=by simpa [w,S] using And.intro hr hrk
  let z:Fin e.toNat→ℂ:=fun i=>R (w+(i.val:ℂ))
  let v:Fin e.toNat→ℂ:=fun i=>P (z i)
  have hwi(i:Fin e.toNat):w+(i.val:ℂ)∈S k:=by simpa [S] using hw
  have hzi(i:Fin e.toNat):z i∈S h:=Rm (hwi i)
  have hzLow(i:Fin e.toNat):(z i).im<ε:=hLow _ (hwi i) (by simpa [w] using hrδ)
  have hVz(i:Fin e.toNat):F (v i)=Q w:=by
    dsimp [v,z]
    rw [Re _ (hwi i)]
    simpa using B.af.per hw (i.val:ℤ)
  have hTi(i:Fin e.toNat):T (z i)=w+(i.val:ℂ):=TR _ (hwi i)
  have hInt:=actual_peripheral_lift_int_shift Tp
  have hvI:Injective v:=by
    intro i j heq
    obtain ⟨n,hn⟩:=hInj (z i) (hzi i) (z j) (hzi j) (hzLow i) (hzLow j) heq
    have hTE:=congrArg T hn
    rw [hTi j,hInt _ (hzi i) n,hTi i] at hTE
    have hE:=congrArg Complex.re hTE
    simp [Complex.mul_re] at hE
    have hE':(j.val:ℤ)=(i.val:ℤ)+n*e:=by
      exact_mod_cast (show (j.val:ℝ)=(i.val:ℝ)+(n:ℝ)*(e:ℝ) by linarith)
    have hi0:(0:ℤ)≤(i.val:ℤ):=by omega
    have hj0:(0:ℤ)≤(j.val:ℤ):=by omega
    have hi:(i.val:ℤ)<e:=by omega
    have hj:(j.val:ℤ)<e:=by omega
    have hM:=congrArg (fun n:ℤ=>n%e) hE'
    rw [Int.add_mul_emod_self_right,Int.emod_eq_of_lt hi0 hi,Int.emod_eq_of_lt hj0 hj] at hM
    exact Fin.ext (by omega)
  have hvSub:range v⊆{z:ℂ|z∈Y∧F z=Q w}:=by
    rintro _ ⟨i,rfl⟩
    exact ⟨A.af.maps (hzi i),hVz i⟩
  obtain ⟨hFin,hD⟩:=hFib (Q w) (B.af.maps hw)
  have hN:=(Set.ncard_le_ncard hvSub hFin).trans hD
  rw [Set.ncard_range_of_injective hvI] at hN
  have hN':e.toNat≤D:=by simpa using hN
  exact ⟨e,he,hN',actual_strip_equiv_exact_degree_height A.af.h_pos B.af.h_pos he Td Rd Tm Rm RT TR Tp⟩

/-- Source peripheral width comparison using true local physical
return covering multiplicity only. -/
theorem actual_peripheral_width_le_physical_degree {Y Y':Set ℂ}{N N':Filter ℂ}
    {P Q F θ θ':ℂ→ℂ}{h k:ℝ}(A:UniversalEnd Y N θ P h)(B:UniversalEnd Y' N' θ' Q k)
    (hY:IsOpen Y)(Fd:DifferentiableOn ℂ F Y)(Fn:∀z∈Y,deriv F z≠0)
    (M:MapsTo F Y Y')(hCover:IsCoveringMap M.restrict)
    (hEnd:∀O∈N',∃δ>0,∀z∈S h,z.im<δ→F (P z)∈O)
    {D:ℕ}(hFib:∀w∈Y',({z:ℂ|z∈Y∧F z=w}:Set ℂ).Finite∧
      {z:ℂ|z∈Y∧F z=w}.ncard≤D):
    h⁻¹≤(D:ℝ)*k⁻¹:=by
  obtain ⟨e,he,hD,hHeight⟩:=actual_peripheral_degree_le_physical_fibers A B hY Fd Fn M hCover hEnd hFib
  have heR:0<(e:ℝ):=by exact_mod_cast he
  have hD':(e:ℝ)≤D:=by exact_mod_cast (show e≤D by omega)
  have hEq:h⁻¹=(e:ℝ)*k⁻¹:=by
    rw [←hHeight]
    field_simp [heR.ne',A.af.h_pos.ne']
  rw [hEq]
  exact mul_le_mul_of_nonneg_right hD' (inv_nonneg.mpr B.af.h_pos.le)

end GeneralMultibrot.ActualDLRealAttachment
