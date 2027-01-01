/-
Exact annular modulus law for genuine whole-annulus covers of
known physical fiber cardinal. The complete cyclic fibers
identify the positive strip deck index with that cardinal.
The inverse strip, scaled by the actual deck integer, supplies
the reverse Schwarz inequality without assuming either upper
boundary extension or local connectivity.
-/
module
public import GeneralMultibrot.CanonicalActualPeripheralFiberCount
public import GeneralMultibrot.CanonicalActualAnnularChart

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip (UniversalEnd)
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal (AF)
open GeneralMultibrot.BoundedCoverWidth (verticalStrip strip_degree_bound)
namespace GeneralMultibrot.ActualAnnularHeightDegree
set_option maxHeartbeats 6000000

theorem actual_strip_equiv_exact_degree_height {h k:ℝ} {T R:ℂ→ℂ} {e:ℤ}
    (hh:0 < h) (hk:0 < k) (he:0 < e)
    (Td:DifferentiableOn ℂ T (S h)) (Rd:DifferentiableOn ℂ R (S k))
    (Tm:MapsTo T (S h) (S k)) (Rm:MapsTo R (S k) (S h))
    (hRT:∀z∈S h,R (T z)=z) (hTR:∀z∈S k,T (R z)=z)
    (Tp:∀z∈S h,T (z+1)=T z+e):
    (e:ℝ)*h=k:=by
  let g:ℂ→ℂ:=fun z=>-I*T (I*z)
  have hg:DifferentiableOn ℂ g (verticalStrip h):=
    (show DifferentiableOn ℂ (fun _ : ℂ=>-I) (verticalStrip h) from differentiableOn_const _).mul (Td.comp (by fun_prop) rotate_to_horizontal)
  have hMap:MapsTo g (verticalStrip h) (verticalStrip k):=
    fun z hz=>rotate_to_vertical (Tm (rotate_to_horizontal hz))
  have hPerV:∀s∈verticalStrip h,g (s+I)=g s+((e:ℝ):ℂ)*I:=by
    intro s hs
    have hSub:I*s-1∈S h:=by
      have eh:=rotate_to_horizontal hs
      change 0<(I*s).im∧(I*s).im<h at eh
      change 0<(I*s-1).im∧(I*s-1).im<h
      simpa only [sub_im,one_im,sub_zero] using eh
    have heq:=Tp (I*s-1) hSub
    have heq':T (I*s-1)=T (I*s)-(e:ℂ):=by
      rw [sub_add_cancel] at heq
      linear_combination -heq
    have hArg:I*(s+I)=I*s-1:=by linear_combination I_sq
    dsimp [g]
    rw [hArg,heq']
    push_cast
    ring
  have heR:0 < (e:ℝ):=by exact_mod_cast he
  have hForward:=strip_degree_bound hh heR hg hMap hPerV
  have hRper:=actual_peripheral_reverse_deck Tm Rm hRT hTR Tp
  let u:ℂ→ℂ:=fun z=>-I*R (I*((e:ℂ)*z))
  have hScale:MapsTo (fun z:ℂ=>(e:ℂ)*z) (verticalStrip (k/(e:ℝ))) (verticalStrip k):=by
    intro z hz
    have hRe:((e:ℂ)*z).re=(e:ℝ)*z.re:=by simp [mul_re]
    change 0 < ((e:ℂ)*z).re∧((e:ℂ)*z).re < k
    rw [hRe]
    exact ⟨mul_pos heR hz.1,by have:=(lt_div_iff₀ heR).1 hz.2;nlinarith⟩
  have hScaleH:MapsTo (fun z:ℂ=>I*((e:ℂ)*z)) (verticalStrip (k/(e:ℝ))) (S k):=
    rotate_to_horizontal.comp hScale
  have hu:DifferentiableOn ℂ u (verticalStrip (k/(e:ℝ))):=
    (show DifferentiableOn ℂ (fun _ : ℂ=>-I) (verticalStrip (k/(e:ℝ))) from differentiableOn_const _).mul (Rd.comp (by fun_prop) hScaleH)
  have hUMap:MapsTo u (verticalStrip (k/(e:ℝ))) (verticalStrip h):=
    fun z hz=>rotate_to_vertical (Rm (hScaleH hz))
  have hUPer:∀z∈verticalStrip (k/(e:ℝ)),u (z+I)=u z+((1:ℝ):ℂ)*I:=by
    intro z hz
    have hSub:I*((e:ℂ)*z)-(e:ℂ)∈S k:=by
      have hh':=hScaleH hz
      change 0<(I*((e:ℂ)*z)).im∧(I*((e:ℂ)*z)).im<k at hh'
      change 0<(I*((e:ℂ)*z)-(e:ℂ)).im∧(I*((e:ℂ)*z)-(e:ℂ)).im<k
      simpa only [sub_im,intCast_im,sub_zero] using hh'
    have hArg:I*((e:ℂ)*(z+I))=I*((e:ℂ)*z)-(e:ℂ):=by
      linear_combination (e:ℂ)*I_sq
    have heq:=hRper (I*((e:ℂ)*z)-(e:ℂ)) hSub
    have hEq:R (I*((e:ℂ)*z)-(e:ℂ))=R (I*((e:ℂ)*z))-1:=by
      rw [sub_add_cancel] at heq
      linear_combination -heq
    dsimp [u]
    rw [hArg,hEq]
    push_cast
    ring
  have hBack:=strip_degree_bound (div_pos hk heR) (show 0 < (1:ℝ) by norm_num) hu hUMap hUPer
  have hBack':k/(e:ℝ) ≤ h:=by simpa only [one_mul] using hBack
  have hKle: k ≤ (e:ℝ)*h:=by have:= (div_le_iff₀ heR).1 hBack';nlinarith
  exact le_antisymm hForward hKle

/-- For complete cyclic physical fibers, the positive deck
integer is the exact total physical fiber count at every target
point, not only in a truncated low collar. -/
theorem actual_full_peripheral_deck_eq_physical_fiber {Y Y':Set ℂ} {N N':Filter ℂ}
    {P Q F T R:ℂ→ℂ} {h k:ℝ} {e:ℤ} (he:0 < e)
    (A:AF Y N P h) (B:AF Y' N' Q k)
    (hP:∀z∈S h,∀w∈S h,P z=P w→∃n:ℤ,w=z+n)
    (hQ:∀z∈S k,∀w∈S k,Q z=Q w→∃n:ℤ,w=z+n)
    (Tm:MapsTo T (S h) (S k)) (Rm:MapsTo R (S k) (S h))
    (hRT:∀z∈S h,R (T z)=z) (hTR:∀z∈S k,T (R z)=z)
    (Te:∀z∈S h,Q (T z)=F (P z)) (Re:∀z∈S k,F (P (R z))=Q z)
    (Tp:∀z∈S h,T (z+1)=T z+e)
    {w:ℂ} (hw:w∈S k):
    {v:ℂ|v∈Y∧F v=Q w}.ncard=e.toNat:=by
  let z:Fin e.toNat→ℂ:=fun i=>R (w+(i.val:ℂ))
  let v:Fin e.toNat→ℂ:=fun i=>P (z i)
  have hwi(i:Fin e.toNat):w+(i.val:ℂ)∈S k:=by simpa [S] using hw
  have hzi(i:Fin e.toNat):z i∈S h:=Rm (hwi i)
  have hVz(i:Fin e.toNat):F (v i)=Q w:=by
    dsimp [v,z]
    rw [Re _ (hwi i)]
    simpa using B.per hw (i.val:ℤ)
  have hTi(i:Fin e.toNat):T (z i)=w+(i.val:ℂ):=hTR _ (hwi i)
  have hInt := actual_peripheral_lift_int_shift Tp
  have hvI:Injective v:=by
    intro i j heq
    obtain ⟨n,hn⟩:=hP (z i) (hzi i) (z j) (hzi j) heq
    have hTE:=congrArg T hn
    rw [hTi j,hInt _ (hzi i) n,hTi i] at hTE
    have hE:=congrArg Complex.re hTE
    simp [Complex.mul_re] at hE
    have hE':(j.val:ℤ)=(i.val:ℤ)+n*e:=by
      exact_mod_cast (show (j.val:ℝ)=(i.val:ℝ)+(n:ℝ)*(e:ℝ) by linarith)
    have hi0:(0:ℤ) ≤ (i.val:ℤ):=by omega
    have hj0:(0:ℤ) ≤ (j.val:ℤ):=by omega
    have hi:(i.val:ℤ) < e:=by omega
    have hj:(j.val:ℤ) < e:=by omega
    have hM:=congrArg (fun m:ℤ=>m%e) hE'
    rw [Int.add_mul_emod_self_right,Int.emod_eq_of_lt hi0 hi,Int.emod_eq_of_lt hj0 hj] at hM
    exact Fin.ext (by omega)
  have hvFull:range v={y:ℂ|y∈Y∧F y=Q w}:=by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨A.maps (hzi i),hVz i⟩
    · rintro ⟨hy,hFy⟩
      obtain ⟨u,hu,huP⟩:=A.surj y hy
      have hQe:Q w=Q (T u):=by rw [Te _ hu,huP,hFy]
      obtain ⟨n,hn⟩:=hQ w hw (T u) (Tm hu) hQe
      have hmod0:0 ≤ n%e:=Int.emod_nonneg _ he.ne'
      have hmode:n%e < e:=Int.emod_lt_of_pos _ he
      let i:Fin e.toNat:=⟨(n%e).toNat,by omega⟩
      let l:ℤ:=n/e
      have hIndex:(i.val:ℤ)+l*e=n:=by
        dsimp [i,l]
        rw [Int.toNat_of_nonneg hmod0]
        exact Int.emod_add_ediv_mul n e
      have hShift:z i+(l:ℂ)∈S h:=CanonicalIdeal.add_mem (hzi i) l
      have hLift:T u=T (z i+(l:ℂ)):=by
        rw [hn,hInt _ (hzi i) l,hTi i]
        have hC:=congrArg (fun n:ℤ=>(n:ℂ)) hIndex
        push_cast at hC
        linear_combination -hC
      have hPhys:=congrArg R hLift
      rw [hRT _ hu,hRT _ hShift] at hPhys
      refine ⟨i,?_⟩
      rw [←huP,hPhys,A.per (hzi i) l]
  rw [←hvFull,Set.ncard_range_of_injective hvI]
  simp

/-- Physical complete annular degree-height law. Both universal
ends arise from their actual one-hole rings in applications,
and the physical fiber count is verified directly. -/
theorem actual_full_annular_degree_height {Y Y':Set ℂ} {N N':Filter ℂ}
    {P Q F θ θ':ℂ→ℂ} {h k:ℝ} {D:ℕ}
    (A:UniversalEnd Y N θ P h) (B:UniversalEnd Y' N' θ' Q k)
    (hP:∀z∈S h,∀w∈S h,P z=P w→∃n:ℤ,w=z+n)
    (hQ:∀z∈S k,∀w∈S k,Q z=Q w→∃n:ℤ,w=z+n)
    (hY:IsOpen Y) (Fd:DifferentiableOn ℂ F Y)
    (Fder:∀z∈Y,deriv F z≠0) (Fm:MapsTo F Y Y') (Fc:IsCoveringMap Fm.restrict)
    (hEnd:∀O∈N',∃δ>0,∀z∈S h,z.im<δ→F (P z)∈O)
    (hCard:∀w∈Y',{z:ℂ|z∈Y∧F z=w}.ncard=D):
    (D:ℝ)*h=k:=by
  obtain ⟨T,R,e,he,Td,Rd,Tm,Rm,Te,Re,hRT,hTR,Tp,_⟩:=
    actual_cover_low_peripheral_equiv A.af B hY Fd Fder Fm Fc hEnd
  let w:ℂ:=(k/2:ℝ)*I
  have hw:w∈S k:=by
    have hh:=B.af.h_pos
    simp [w,S,hh]
  have hCount:=actual_full_peripheral_deck_eq_physical_fiber he A.af B.af hP hQ Tm Rm hRT hTR Te Re Tp hw
  have hE:e.toNat=D:=hCount.symm.trans (hCard _ (B.af.maps hw))
  have heD:(e:ℝ)=(D:ℝ):=by
    rw [←hE]
    exact_mod_cast (Int.toNat_of_nonneg he.le).symm
  rw [←heD]
  exact actual_strip_equiv_exact_degree_height A.af.h_pos B.af.h_pos he Td Rd Tm Rm hRT hTR Tp

end GeneralMultibrot.ActualAnnularHeightDegree
