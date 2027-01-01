/- The exact low target circle has a genuine pulled Jordan collar
around the specified source core of the actual finite physical
cover. The parametrization is the literal inverse universal strip
chart scaled by its positive integer degree. It is not presumed
holomorphic. Its target frontier and exact fibers are checked. -/
module
public import GeneralMultibrot.ActualPrimitiveTopologicalFunnel
public import GeneralMultibrot.ActualPrimitiveTopologicalCoverFibers
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualPrimitiveTopologicalFunnel
open GeneralMultibrot.ActualPrimitiveTopologicalCoverFibers
namespace GeneralMultibrot.ActualPrimitiveTopologicalPulledFunnel
set_option maxHeartbeats 3300000

theorem actual_topological_pulled_funnel {K X Y:Set ℂ}{M:Filter ℂ}
    {P Q F T R θ:ℂ→ℂ}{h k:ℝ}{m:ℕ}(hm:0<m)
    (hK:IsCompact K)(hKn:K.Nonempty)(hX:IsOpen X)(hXK:X⊆Kᶜ)
    (A:UniversalEnd X (𝓝ˢ K) θ Q k)(B:AF Y M P h)
    (hNear:∃O∈𝓝ˢ K,O\K⊆X)
    (hLocal:∀u∈X,∃O:Set ℂ,IsOpen O∧u∈O∧InjOn F O)
    (Tc:ContinuousOn T (S k))(Rc:ContinuousOn R (S h))
    (Tm:MapsTo T (S k) (S h))(Rm:MapsTo R (S h) (S k))
    (hRT:∀z∈S k,R (T z)=z)(hTR:∀z∈S h,T (R z)=z)
    (hComm:∀z∈S k,P (T z)=F (Q z))
    (Tper:∀z∈S k,∀n:ℤ,T (z+n)=T z+((m:ℤ)*n:ℤ))
    (Rper:∀z∈S h,∀n:ℤ,R (z+((m:ℤ)*n:ℤ))=R z+n)
    (Tlow:∀ε>0,∃δ>0,∀z∈S k,z.im<δ→(T z).im<ε)
    (Rlow:∀ε>0,∃δ>0,∀z∈S h,z.im<δ→(R z).im<ε)
    (hPFib:∀z∈S (h/2),∀w∈S (h/2),P z=P w→∃n:ℤ,w=z+n)
    {s:ℝ}(hs:0<s)(hsh:s<h/2):
    let C:=fun z:ℂ=>Q (R ((m:ℂ)*z))
    let U:=K∪C '' S (s/(m:ℝ))
    TauCeti.IsJordanDomain U∧
      frontier U=(fun t:ℝ=>C ((t:ℂ)+(s/(m:ℝ):ℝ)*I)) '' Icc 0 1∧
      (∀z∈S (h/(m:ℝ)),F (C z)=P ((m:ℂ)*z))∧
      (∀z∈S (h/(m:ℝ)),C z∈X) :=by
  let mR:ℝ:=(m:ℝ)
  have hmR:0<mR:=by change 0<(m:ℝ);exact_mod_cast hm
  have hmC:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
  let C:ℂ→ℂ:=fun z=>Q (R ((m:ℂ)*z))
  let U:=K∪C '' S (s/mR)
  let H:=h/mR
  let y:=s/mR
  have hy:0<y:=div_pos hs hmR
  have hyH:y<H:=div_lt_div_of_pos_right (hsh.trans (half_lt_self B.h_pos)) hmR
  have hScale:MapsTo (fun z:ℂ=>(m:ℂ)*z) (S H) (S h):=by
    intro z hz
    change 0<((m:ℂ)*z).im∧((m:ℂ)*z).im<h
    have he:((m:ℂ)*z).im=mR*z.im:=by simp[mR,mul_im]
    rw[he]
    exact ⟨mul_pos hmR hz.1,by simpa[mul_comm] using (lt_div_iff₀ hmR).1 hz.2⟩
  have hCmap:MapsTo C (S H) X:=A.af.maps.comp (Rm.comp hScale)
  have hCc:ContinuousOn C (S H):=A.af.diff.continuousOn.comp
    (Rc.comp (by fun_prop) hScale) (Rm.comp hScale)
  have hCcomm:∀z∈S H,F (C z)=P ((m:ℂ)*z):=by
    intro z hz
    change F (Q (R ((m:ℂ)*z)))=P ((m:ℂ)*z)
    rw[←hComm _ (Rm (hScale hz)),hTR _ (hScale hz)]
  have hCper:∀z∈S H,∀n:ℤ,C (z+n)=C z:=by
    intro z hz n
    change Q (R ((m:ℂ)*(z+n)))=Q (R ((m:ℂ)*z))
    rw[show (m:ℂ)*(z+n)=(m:ℂ)*z+((m:ℤ)*n:ℤ) by push_cast;ring,
      Rper _ (hScale hz) n,A.af.per (Rm (hScale hz))]
  have hCFib:∀z∈S H,∀w∈S H,z.im≤y→w.im≤y→C z=C w→∃n:ℤ,w=z+n:=by
    intro z hz w hw hzy hwy he
    have hZ:T (R ((m:ℂ)*z))∈S (h/2):=by
      rw[hTR _ (hScale hz)]
      have hIm:((m:ℂ)*z).im=mR*z.im:=by simp[mR,mul_im]
      change 0<((m:ℂ)*z).im∧((m:ℂ)*z).im<h/2
      rw[hIm]
      have h:=mul_le_mul_of_nonneg_left hzy hmR.le
      dsimp[y] at h
      rw[show mR*(s/mR)=s by field_simp] at h
      exact ⟨mul_pos hmR hz.1,h.trans_lt hsh⟩
    have hW:T (R ((m:ℂ)*w))∈S (h/2):=by
      rw[hTR _ (hScale hw)]
      have hIm:((m:ℂ)*w).im=mR*w.im:=by simp[mR,mul_im]
      change 0<((m:ℂ)*w).im∧((m:ℂ)*w).im<h/2
      rw[hIm]
      have h:=mul_le_mul_of_nonneg_left hwy hmR.le
      dsimp[y] at h
      rw[show mR*(s/mR)=s by field_simp] at h
      exact ⟨mul_pos hmR hw.1,h.trans_lt hsh⟩
    obtain ⟨n,hn⟩:=actual_topological_cover_half_fibers A.af B hLocal Tc Rc Tm Rm hRT hTR hComm Tper Tlow Rlow hPFib
      (Rm (hScale hz)) (Rm (hScale hw)) hZ hW he
    refine ⟨n,mul_left_cancel₀ hmC ?_⟩
    have he':T (R ((m:ℂ)*w))=T (R ((m:ℂ)*z))+((m:ℤ)*n:ℤ):=by
      rw[hn,Tper _ (Rm (hScale hz)) n]
    rw[hTR _ (hScale hw),hTR _ (hScale hz)] at he'
    push_cast at he' ⊢
    linear_combination he'
  have hCLow:∀O:Set ℂ,IsOpen O→K⊆O→∃δ>0,∀z∈S H,z.im<δ→C z∈O:=by
    intro O hOo hKO
    obtain ⟨a,ha,haO⟩:=A.af.low O (hOo.mem_nhdsSet.mpr hKO)
    obtain ⟨δ,hδ,hR⟩:=Rlow a ha
    refine ⟨δ/mR,div_pos hδ hmR,fun z hz hzi=>?_⟩
    have hzδ:((m:ℂ)*z).im<δ:=by
      have he:((m:ℂ)*z).im=mR*z.im:=by simp[mR,mul_im]
      rw[he];simpa[mul_comm] using (lt_div_iff₀ hmR).1 hzi
    exact haO _ (Rm (hScale hz)) (hR _ (hScale hz) hzδ)
  have hCOnto:∃O:Set ℂ,IsOpen O∧K⊆O∧O\K⊆C '' S y:=by
    obtain ⟨τ,hτ,hT⟩:=Tlow s hs
    obtain ⟨V,hV,hVO⟩:=A.onto τ hτ
    obtain ⟨W,hW,hWX⟩:=hNear
    obtain ⟨O,hOO,hKO,hOV⟩:=mem_nhdsSet_iff_exists.1 (inter_mem hV hW)
    refine ⟨O,hOO,hKO,?_⟩
    intro z hz
    have hzX:=hWX ⟨(hOV hz.1).2,hz.2⟩
    obtain ⟨u,hu,heu⟩:=hVO ⟨(hOV hz.1).1,hzX⟩
    have huK:u∈S k:=⟨hu.1,hu.2.trans_le (min_le_right _ _)⟩
    have huτ:u.im<τ:=hu.2.trans_le (min_le_left _ _)
    let v:=T u/(m:ℂ)
    have hvim:v.im=(T u).im/mR:=by simp[v,mR,Complex.div_ofReal_im]
    have hv:v∈S y:=by
      change 0<v.im∧v.im<s/mR
      rw[hvim]
      exact ⟨div_pos (Tm huK).1 hmR,div_lt_div_of_pos_right (hT _ huK huτ) hmR⟩
    have hvEq:(m:ℂ)*v=T u:=by dsimp[v];field_simp
    exact ⟨v,hv,by change Q (R ((m:ℂ)*v))=z;rw[hvEq,hRT _ huK,heu]⟩
  have hCOpen:IsOpen (C '' S y):=by
    let D:={z∈S k | (T z).im<s}
    have hD:IsOpen D:=by
      rw[isOpen_iff_mem_nhds]
      intro z hz
      exact inter_mem ((isOpen_S k).mem_nhds hz.1)
        ((continuous_im.continuousAt.comp (Tc.continuousAt ((isOpen_S k).mem_nhds hz.1))).eventually (Iio_mem_nhds hz.2))
    -- The specified reverse lift sends the entire target band
    -- onto the literal true open preimage of that band.
    have hEq:C '' S y=Q '' D:=by
      apply subset_antisymm
      · rintro _ ⟨z,hz,rfl⟩
        have hzH:z∈S H:=⟨hz.1,hz.2.trans hyH⟩
        refine ⟨R ((m:ℂ)*z),⟨Rm (hScale hzH),?_⟩,rfl⟩
        rw[hTR _ (hScale hzH)]
        have he:((m:ℂ)*z).im=mR*z.im:=by simp[mR,mul_im]
        rw[he];simpa[mul_comm] using (lt_div_iff₀ hmR).1 hz.2
      · rintro _ ⟨z,hz,rfl⟩
        let w:=T z/(m:ℂ)
        have he:w.im=(T z).im/mR:=by simp[w,mR,Complex.div_ofReal_im]
        have hw:w∈S y:=by
          change 0<w.im∧w.im<s/mR
          rw[he]
          exact ⟨div_pos (Tm hz.1).1 hmR,div_lt_div_of_pos_right hz.2 hmR⟩
        exact ⟨w,hw,by change Q (R ((m:ℂ)*w))=Q z;rw[show (m:ℂ)*w=T z by dsimp[w];field_simp,hRT _ hz.1]⟩
    rw[hEq]
    rw[isOpen_iff_mem_nhds]
    rintro w ⟨z,hz,rfl⟩
    have hh:=(A.af.diff.analyticAt ((isOpen_S k).mem_nhds hz.1)).hasStrictDerivAt
    rw[←hh.map_nhds_eq (A.af.deriv_ne _ hz.1)]
    exact image_mem_map (hD.mem_nhds hz)
  have hFunnel:=actual_topological_funnel hK hKn hy hyH hCc (fun z hz=>hXK (hCmap hz)) hCper hCFib hCOpen hCLow hCOnto
  exact ⟨hFunnel.1,hFunnel.2,hCcomm,fun z hz=>hCmap hz⟩
end GeneralMultibrot.ActualPrimitiveTopologicalPulledFunnel
