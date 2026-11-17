#!/usr/bin/env python3
"""Linux Landlock: read anywhere, write only beneath the supplied lane path.
No interposition, path redirection, proof/source modification or syscall emulation.
The restriction is inherited by exec; forbidden report writes fail normally.
"""
import ctypes,os,sys
libc=ctypes.CDLL(None,use_errno=True)
libc.syscall.restype=ctypes.c_long
abi=libc.syscall(444,0,0,1)
if abi<1:raise OSError(ctypes.get_errno(),'Landlock is required; refusing unrestricted execution')
rights=sum(1<<i for i in [1,4,5,6,7,8,9,10,11,12])
if abi>=2:rights|=1<<13
if abi>=3:rights|=1<<14
class Ruleset(ctypes.Structure):_fields_=[('handled_access_fs',ctypes.c_uint64)]
class Beneath(ctypes.Structure):
 _pack_=1
 _fields_=[('allowed_access',ctypes.c_uint64),('parent_fd',ctypes.c_int32)]
rs=Ruleset(rights);fd=libc.syscall(444,ctypes.byref(rs),ctypes.sizeof(rs),0)
if fd<0:raise OSError(ctypes.get_errno(),'landlock_create_ruleset')
pathfd=os.open(sys.argv[1],os.O_PATH|os.O_CLOEXEC);rule=Beneath(rights,pathfd)
if libc.syscall(445,fd,1,ctypes.byref(rule),0)<0:raise OSError(ctypes.get_errno(),'landlock_add_rule')
if libc.prctl(38,1,0,0,0)<0:raise OSError(ctypes.get_errno(),'PR_SET_NO_NEW_PRIVS')
if libc.syscall(446,fd,0)<0:raise OSError(ctypes.get_errno(),'landlock_restrict_self')
os.close(pathfd);os.close(fd)
os.execvp(sys.argv[2],sys.argv[2:])
