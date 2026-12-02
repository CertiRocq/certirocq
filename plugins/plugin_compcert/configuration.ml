(* CertiRocq (MIT). Stand-in for CompCert's Configuration: x86-64 Linux values, checked by
   prepare.sh. *)
let arch = "x86"
let model = "64"
let abi = "standard"
let system = "linux"
let is_big_endian = false
let asm_supports_cfi = true
let pic_supported = true
let gnu_toolchain = true
let elf_target = true
let has_runtime_lib = true
let has_standard_headers = true
let stdlib_path = ""
let prepro = ["gcc"; "-m64"; "-U__GNUC__"; "-U__SIZEOF_INT128__"; "-E"]
let asm = ["gcc"; "-m64"; "-c"]
let linker = ["gcc"; "-m64"]
type response_file_style = Gnu | Diab | Unsupported
let response_file_style = Gnu
